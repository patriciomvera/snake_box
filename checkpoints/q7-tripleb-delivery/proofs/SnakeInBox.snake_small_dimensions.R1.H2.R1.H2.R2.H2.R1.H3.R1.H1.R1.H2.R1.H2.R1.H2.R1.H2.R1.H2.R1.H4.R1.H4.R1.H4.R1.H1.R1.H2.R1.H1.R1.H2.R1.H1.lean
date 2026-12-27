import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb8d6a236)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17627c4d893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf0dda256)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15226444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xd7da8248)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x20230440841)) (.fork (leaf 0x1762bc5582b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1dc39857) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x120810)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x14620c11803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xff5f725e)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a22c448889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xe3dc037e)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x115623444)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de3a4738a7)) (.fork (leaf 0xea1cc32855) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10413f) (leaf 0x11e80c)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x4f01e)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xf8dea25a)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x146685286))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x12689c)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3345688d)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x110619430)) (leaf 0x1be36c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd0d9a244)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22c454889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd619431843) (leaf 0x131832)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e27c4b893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe95cb252)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xb0d5a2b2)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x138840)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbdd742e6)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf4de2258)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1de39c5786f)) (.fork (leaf 0x19a2444688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc214427849) (leaf 0xdbdb024a)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2c45682d) (leaf 0x2b5))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10de14266)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021e434839) (leaf 0x13666527e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x121892)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1025fd260)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a25449815) (leaf 0x1478de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe6dc6250)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ba36c6a8d3)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x118e2a26c)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1d432835) (leaf 0x13065927a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x11f80e)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2102202402803004)) (.fork (leaf 0x1c62cc51883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xfbdf03de)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e638c698b3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x12781e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1de39c578a7)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x11361f26a)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da394668ad)) (.fork (leaf 0x12622c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd45a1246)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1328b4)) (leaf 0x1ee37c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x117197) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xed5d3254)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb4d62234)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x1398c2)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61cc29833) (leaf 0x126645274))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xbbd702de)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12c828)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13623445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd9dac248)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x10ce12266)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x106a0b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xcad8e240)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x15222414809)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1005f93f0)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a625c49883) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1288a0)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1a233c668cb)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x11762726c)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21d432855) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc357f2fc)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x6604c)) (.fork (leaf 0x14227c48821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xfadee25c)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19e2bc4788b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdfdb824c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee35c5b897)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x11161b434)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd259d338)) (leaf 0x1121bd))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xda19416825)) (.fork (leaf 0x1762bc568ab) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x105e04406)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e27c4b817) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xeb5cf252)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb2d5e2ba)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x11ee36270)) (leaf 0x1181df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 29 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 31 5 (by decide))⟩,(bitC h 46 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da39452865)) (.fork (leaf 0xf21d439865) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12d8aa)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023c4778d1)) (.fork (leaf 0x19a2b44680d) (leaf 0x145683286))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xdcdb224a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023c440871)) (.fork (leaf 0x15a2944682d) (leaf 0x2bd))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x134838)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x107147) (leaf 0xced96242)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1035ff260)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x117195) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe7dc8250)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3ac728e3)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ea1d432835) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc758723e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12f82e)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a224447889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe2dbe37a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x17e2ec578ab)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x114621440)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23bc738af)) (.fork (leaf 0x18624c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x720dc1a833)) (.fork (leaf 0x1762bc558a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x109e0c264)) (leaf 0x1be35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x112a23)) (.fork (leaf 0x1b22644b889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xeedd63aa)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb6d66234)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x122e3e272)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1e61cc31853) (leaf 0x125643484))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb9d6c236)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x10ea1b)) (.fork (leaf 0x17627c4d88b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf1ddc256)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1922a444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xd8daa248)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1338b6)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d239c54869)) (.fork (leaf 0xee1cc2b837) (leaf 0x13466127c))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc9d8c240)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x12222408809)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x150870))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xffdf825e)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13625c49883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe45c1380)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba354668c5)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1368bc)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 18 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 11 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ea1d439865) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x5b036)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12e82c)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19e27c4788b) (leaf 0x144858))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xdf5b724c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de33c5788f)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x110e1a432)) (leaf 0x1be36c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x104a07) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd1d9c244)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x14227c1081f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe619431843) (leaf 0x105603262)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x11de34270)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da39471865)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12964b276))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x11d88a)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023fc60881)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xf5de4258)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x114a27)) (.fork (leaf 0x19a2344580d) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xdc5b124a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xea1cc32863)) (.fork (leaf 0x1da2f4568a5) (leaf 0x2b9))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x10e615266)) (leaf 0x1181d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xcdd94242)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x102dfe260)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe75c7250)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1be36c6b8d3)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1378be)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 26 7 (by decide))⟩,(bitC h 43 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e23a4738e5)) (.fork (leaf 0xea1942a835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc658523e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2402803004003004)) (.fork (leaf 0x15a2a4528a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfcdf225c)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e638c59873)) (.fork (leaf 0x14224447889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe25bd24e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1622bc568ab)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x113e2043e)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e23bc758e7)) (.fork (leaf 0x18622c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd55a3246)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10960b264)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1422644b889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xee5d5254)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xb5d64234)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x121e3c272)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(prev h 28 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbcd722e2)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1b62ec4d893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf3de0258)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de39c678af)) (.fork (leaf 0x15623c45883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12589a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xea1cc2a853)) (.fork (leaf 0x1da2b45582d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x10d613266)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021e43a869) (leaf 0x13f84e))) (.fork (.fork (leaf 0xae12423843) (leaf 0xcbd9031e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1308b0)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe65c5250)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1da3ac668cb)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x117e2826c)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 7 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21d42a835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc4581300)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x6a054)) (.fork (leaf 0x16629451883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xfb5ef3dc)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15e27c4780f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe05b9370)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c4f89b)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x111e1c436)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e23b4668ad)) (.fork (leaf 0x2022043c841) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd216424809) (leaf 0x123816)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xea1941a825)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1548f8))) (.fork (.fork (leaf 0xea19431845) (leaf 0x106e06262)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x10d197) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12a8a4)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11a804)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x11fe38270)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 31 7 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d239c718a7)) (.fork (leaf 0xfa1d439865) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xf7de825a)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023c4748d1)) (.fork (leaf 0x15e27c4888f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xdd5b324a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2b44682d) (leaf 0x63e))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x10fe18268)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfe1ec3986b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xa212423809) (leaf 0x122814)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22a453889) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x103e00260)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16e27c4c897) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x129822)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3ac738e3)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x108a0f) (leaf 0x11be3026e)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(finish h)⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1d239c72869)) (.fork (leaf 0xf21dc39837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc7d8830e)) (leaf 0x3703e0600b91682a04c038))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x11620c05803)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xfedf625e)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16228448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe35bf37c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1722dc5a8b3)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x114e22442)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13224444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x124818)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762bc5588b) (leaf 0x15687c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10a60d264)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b22844c889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12b8a6)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb7d68236)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x13a844)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 6 6 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec39833) (leaf 0x125643274))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb956b236)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b627c4d893) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf15db256)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19226444809) (leaf 0x142854))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd85a9248)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xea1942a845)) (.fork (leaf 0x1d62bc5588b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x133836)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1dc39837) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x120890)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xff5f73ec)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x12e25449883) (leaf 0x14685c))) (.fork (.fork (leaf 0xba15429845) (leaf 0xe45c124e)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x17e2ec5b8b3)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13683c)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xea1cc32835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x10813f) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5602c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf95eb25a)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685508))) (.fork (.fork (leaf 0xae15429843) (leaf 0xdedb624c)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be33c4f88f)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x110e1a268)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xf61cc3585b) (leaf 0x140850))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd159b244)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22e454889) (leaf 0x153876))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1318b2)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xe9dcc252)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb155b2b4)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x1388c0)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x11d80a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4d897) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf55e3258)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe214427849) (leaf 0xdbdb035e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x20238440861)) (.fork (leaf 0x17a2b45288d) (leaf 0x2b7))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10de14426)) (leaf 0x3b03e0700d91ac3204c058))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021e42c839) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1025fd3f8)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1aa25449815) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe6dc638a)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13783e)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 6 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfa1d42a835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11f88e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x610a212422843084)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xfc5f13e0)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e638c69873)) (.fork (leaf 0x11318f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12789e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee39c5b8a7)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x113e2026a)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x14622c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd4da2246)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762b45588b) (leaf 0x15587a))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x108e0a264)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13225c4a889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xeddd4254)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb5563234)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x12163b272)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 28 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d639c71863)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x126e46274))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xbc5712e0)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b627c4d81b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12c8a8)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13623c45883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12581a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62ec5582b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x10ce12422)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021e43b839) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x103145) (leaf 0xcb58f240)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x19222424809)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x130830)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe5dc4250)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ba36c668cb)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11762744c)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 3 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21d432835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x6704e)) (.fork (leaf 0x14e29451883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xfb5ef25c)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xe05b924c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x17e2ec4f89b)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x111e1c268)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x2022043c871) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd2d9e33a)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x15a29416825)) (.fork (leaf 0x15e2b45588b) (leaf 0x154878))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x106605262)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12a824)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb355f2bc)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x11f637270)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 31 6 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21d439835) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc05792f0)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x85)) (.fork (leaf 0x1be27c4b81f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xf75e725a)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023c4768b1)) (.fork (leaf 0x15e2444788b) (leaf 0x145683504))) (.fork (.fork (leaf 0xe214427811) (leaf 0xdcdb2362)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023e440879)) (.fork (leaf 0x1da2b45282d) (leaf 0x2bf))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x1348b8)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfa1ec3585b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xcf597242)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622a453889) (leaf 0x152874))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1035ff3fc)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3545a875)) (.fork (leaf 0x16e2644b893) (leaf 0x148860))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe7dc838e)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc728e3)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x10616f) (leaf 0x11b62f26e)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 23 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(bitC h 54 0 2 (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21dc39857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc758730c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfe5f525e)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1a224446889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xe35bf24e)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1de3ac578ab)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x114e2226a)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x18628c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd65a5348)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xea1cc1a833)) (.fork (leaf 0x1d62bc558a3) (leaf 0x185703604))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x109e0c416)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1b22644a889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12b826)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11b806)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x12363f272)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x125e44274))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xba56d236)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf25dd256)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de3ac678af)) (.fork (leaf 0x11e23445883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd95ab248)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xde1ac2784b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x10c611266)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xca58d240)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1322240c809)) (.fork (leaf 0x1111a5) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xffdf83ee)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16625c49883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x128820)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1de39c678c7)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x116e2626c)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 18 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xea1cc2a835) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc357f23c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x5d03a)) (.fork (leaf 0x14227c4c821) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12e8ac)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13e23c4580f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdf5b736c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3545a895)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x11161b268)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd1d9c336)) (leaf 0x3783f0600bd1682b04e03c))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2b4558a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xe619431823) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x149862))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xeadce252)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xb255d2b8)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11e635270)) (leaf 0x3bc3f8700df1ac3384f05e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 9 5 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 4 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbf57723a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023f470881)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x108159) (leaf 0x12d82a)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2023c4778e9)) (.fork (leaf 0x19a2b44888d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc214427811) (leaf 0xdc5b1360)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2b45282d) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x10e615428)) (leaf 0x1be3746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x104147) (leaf 0xce595242)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xea1541a815)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x102dfe3fa)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe75c738c)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1d239c728e3)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x11a62d26e)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 3 (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ea1d432855) (leaf 0x13e84c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xc6d8623e)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2a4528a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfcdf23e2)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e634c59873)) (.fork (leaf 0x16224447889) (leaf 0x14585a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe2dbe24e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x17a2ec568ab)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x11462126a)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e23bc758af)) (.fork (leaf 0x14624c41803) (leaf 0x141852))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd5da4246)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762b45582b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x10960b414)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722644b889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xee5d53a8)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xb6565234)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x12263d272)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 28 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbd5732e4)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2023fc778df)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf45e1258)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1de39c6786f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdb5af24a)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xee1cc2b853)) (.fork (leaf 0x17a2c4568a5) (leaf 0x2b3))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x10d613424)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d632c5586b)) (.fork (leaf 0x1021e434859) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x121812)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x151872))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x101dfc260)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14785e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe65c5388)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1be36c678cb)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11862926c)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1d432855) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc4d82302)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x79072)) (.fork (leaf 0x15629c51883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xfbdf025c)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe0dba24c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x17e2dc578a7)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x13583a)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x20220438841) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x123896)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762b4558a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x107607262)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x114197) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xee15c23817) (leaf 0xecdd2254)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb4561234)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x139842)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfa1d439855) (leaf 0x12be50278))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xc157b2f4)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x87)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xf85e925a)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3d479873)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xdd5b3364)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023fc4087f)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x110619268)) (leaf 0x1be36c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x122894)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xee15c1b817)) (.fork (leaf 0x1722c454889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x103e003fe)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x10e1f5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1298a2)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee3cc738e3)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x11c63126e)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e23a473869)) (.fork (leaf 0xf21dc2b837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc8589310)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x12620c09803)) (.fork (leaf 0x1ca29451825) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xfedf63ea)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1a228448889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe3dc024e)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x17a2ec5a8b3)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x11562326a)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1de3ac738af)) (.fork (leaf 0x15224444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x10314b) (leaf 0x124898)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1568fc))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10a60d418)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf05d9256)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb8569236)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x13a8c4)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fca787cf0f16293d967878b129ec73c3c5884f619e1e2c3a7afcf0f16193bd677a8b069ebb3bd45824f5b9dea2c0a7accef516013d5e77a8afe9df33be45744f559df22b9a7a9cef915c93d4677c8ae29e9f3be45704f4d9dfe2a1a7a5ceff15093d2677f8a829e8f3bfc5404f459e162992782cf0514a93d0e7828a529e0f3c1c5234efb9e0e2912788ca371e223bec5144f419e22289279fc91b0a893cf648d84d69e77247c2584f39923a095279bc91d02853cd648e80549e67246401d4f318f6a273c3dc4f2f91d63cb635588269e572484047835301ed3ca63a18f278fa61eca792c5bd134a16ea791c5090ca93c8615a8ecc9e3f15342dd4f1d9dae133c39c84ca9e3703ec4904f19981a303c78bc6ad04a624aa78acbef1db62fc2730c6250c4e18a43158ed30e461c9c49d4dc5924203dc6e280fc9def01444954ef180e601ba779c81110263b3a780c2a30602093417c4efd89d2024c4924ef995ba3b6456f4ef595f6156457e4f0395d625ac5764f0f96123b845854f099562039c5594f139e262b0c5588ab31e123c4c7868eff15863c3c53b8a8715323c4c5628aa115553c26545896315193c3e5598ab114da25745374f139e263c3c77f8a891e1a29ec7848a6b1e0a296c7818ef51df23bf47808ef31de2366c6cc89ea9de33bc44fc4ef39de6281a780cf0114213bf677e8a1e9df33be45174ef59dea28fa781cf0314993c3e77f8f0d1e163c147838a9d153e2a2c5468a8714ee29e45368a6f14ce29545238f0f1df63bdc5138a291446285c7308a149e1f28dc5188a3301e23c3a789caa1155d3c467888a131daa2852788cef7142d3c3e28a89209dff29f476f8a7e9e1b3c2c7848a689e173c2c7868eff1df63bdc51c8a3b1466289c5148a23142e397c50a4f0d9e0e2922785cf0514ad3c267848f071e06292a784cf0514b13c1e5208edd14853c165278ed714a13c0e77a8eff14793bd677c8ef514593be677e8ef914393bf67808efd141d3c067808f031b32365c4f44f039de227da780cef314093bfe77a8efb14553bd677c8ef514353be677e8ef914193bf677e8eff1b2e36544f34eff9de227d277ecef314053bee77a8ef714313bd677c8ef514153be677c8efb1b2a364c4f24efb9de227ca77ccef314013bde77a8a091dee3be46c88d8f13c13be677889ee9def3bcc4fe4ef59dea3bdc6c98d9113c53bde77889f09deb27fc779c91d13f53bc648c89ec9ddf00244cf800a9ddb00244ce800a9dd700244cd800a9dd300244cc800a9dcf00244c9800a9dcb00244c0800a9dc700144a580069dc300144a480069dbf00144a380069dbb00144a280069db700044a180029db300044a080029daf000449f80029dab000449e80029da7247c48d89369da3247448c89349d9f246c48f89329d9b246448e89309d97002c48b80089d93002c48a80089d8f24440054ec5921e002a761c90d00153b06484800a9d7f241c0054ebd9202002a75dc8ff00153ae647e800a9d6f23ec0054eb5913a002a759c89b00153ac644c800a9d5f225c0054ead8fde002a755c7ed00153aa63f5800a9d4f1ad40034ea58d66001a751c6b1000d3a8635780069d3f1a2c0014e9d8d12002a74dc68700153a662b180069d2f15840034e958abe001a749c55d000d3a462ad80069d1f14c40014e8d8a5e000a745c52d00053a2629580029d0f13f40034e8589f6001a741c4f9000d3a0627b80069cff13d40034e7d89e6001a73dc4c9000539e626380029cef13140014e758986000a739c4c1000d39c625f80069cdf12f40034e6d8976001a735c4b9000d39a625b80069ccf12d40034e65891a000a731c48b0005398624480029cbf121c0014e5d800e12140024e5b800e120c0024e59800e12040024e57800e11fc0024e55800e11f40024e53800611ec0004e51800611e40004e4f800611dc0004e4d800611d40004e4b800611cc0004e49800611c40004e47801211bc0054e45801211b40054e43801211ac0054e4188a6002271fc451001138f622780089c7711340044e398896002271bc3e5001138d61f180089c670f840044e3187be0022717c26d000938b613580049c5709a40024e2984ce0012713c2650009389613180049c4709840024e2184be001270fc25d0009387612d80049c3708e40004e19846e000270bc2350001385611980009c2708c40004e11845e0002707c22b0011383611480089c17089c0044e09844a0022703c159000938160ab80049c0705540024e0182a600126ffc151000937f60a780049bf705340024df9829600126fbc149000937d60a380049be704840004df1823e00026f7c11d000137b608d80009bd704640004de9814e00126f3c0a50009379605180049bc702840024de1813e00126efc09d0009377604d80049bb702640024dd9812e00126ebc0950009375603580049ba701a40024dd180ce00126e7c0650009373603180049b9701840024dc980be00126e3c05d0009371602d80049b8701640024dc1805e00026dfc02d000136f601580009b7700a40004db9804e00026dbc025000136d60028023000d36ce0028021000d36c6002801f000d36be002801d000d36b6002801b000d36ae0028019000d36a600080170005369e00080150005369600080130005368e000801100053686000800f0005367e000800d0005) (ReplayFast.packedGroup 6 0xa7c6324f038f6e27443d95103a2063c0c7878ef51eaa2be477c8f4d1e963c4c7858f0d1dfe2b645638adb15162a847848a8b158e02ec52e4f0994ca29e47848a8d15162b245638a6d14de039428989209e132a1c53a8a8515362aac7848abe9e973d2c54a8aa115513d365508f4d15562b047898ada9e0743c45915103966e2cd48818b251e062c9a881cf5515ea3d747b28f07a1e22c827aacf551e0e3c1456091031e9a2ab2783cad71e0a2aec5588ab315aa2b244b28ac69e0b440c5508aa8a20b3d2454851039e923d2c54b4f499e92440c8828f051e0e44047885105a1e6298a881d0e714e544068808921146612b45185101946241a451950ff97c23b945f150fd98363b8c60e50fb98521b5c61550f9a1f224846688359199d43e6667900b19a143de698906f1a653fb67f68d5d084a356a7f6cfed125d3d166be8eed1afd43d66c28eef1b0d3d367a58a9b1e9a439c7868a769e973d2c87a90f31e8943d68738a74a1e7297403f8a5ea1e32c5c493858b163143be0ed8924a1db3ed476786c90f6543ae49285570ce2187a744c92f1d1243a67da88b8a1cf29b477e8a6ea1cb31746378c7118c6319462b89891899438e49285570ce23eda870c92f117e23043a58e88a1bf3b7c76850dd84a209c411d50db925e1cdc85250d98d361bba86bc6290c4e3e2286ac4cf09a224b4210833b04820b3a869c5591dfa184c0ed50d18e3624a2867cf9d1d9d39ce2db8e911ce63b4a866c92d219a274c3b150cd8eb624b2865c19f12713a462d98e910b6d432633f85510b65431e4929081218b021c76850c3994a329c815878f125943060ce8172a17f24bc45c89d3117d3c861588f20a17b079449250bb9bae376c0e050b99bd2378c0e050b790a626ec42c50b5882224ba859c6770a4142c649788eb100a22e2857c2f11c420bda856c7fd0ffe3b3a855c92b06a6012c14150a98aee249a853c1a103463b32852c8cd0fea2302851c6630416248a850c92302c2248c098818902f5427e0f48131038d427621681ed0385426e10780dca133068c03750978d961b447675095878a0d841bd509386d60da4766509187820f1c49c508f92560a24146895120162482846c7210e563b4a845c92d0d3a1f0c39b88cd210d422649085231cfe1482843c75d12594216210835f082d420e0f481e2a103076c0f08df920ff07ac768507d80fa036283dcd13107a345283ccf8505e641de3c687911da541d64058850a0e71e343c587911da6173c49d50718382254c0e2506f90d624a2836c1331f8d3ffe1528ffea0d71f3c3ec893aa0d3014c257892aa0cf24b445c82a51fed3fa62228fe8a0cb1d3428687b2a0c737dc7684fb58e9a3ed2830c5ed0bd6417e35f8ecea0b71d2c82d505d9ac6111c6b2505b8d7e1ed282cc74d0f693fb66ad8d5d1fda234c4965057924e19cc2f78650a0ab1a5c21a82cea0a718dc49d50519012201c767504f850e24aa819c7dd206541365a88b66a0972e640f78b9aa093159c7ce50478fb61ef2822c4dd0c39410e07f89209d173a2c49250418eca24b281fc6ab111a3f0a81ec9250cfe13842fa8fdca07710ac0e2503991da3e2c81bc82b138e20ba81ac53b0a6540ce3418912a063154c413502f9a8a3ba46a3502d86be1052815cca5060e329a814cd131a2a210c4228ed2a04f040449050259242256407d4efd81223bf4490502399023242810ccdb1dce337280fc88710b5403e6b3900ea03b108c207501b931a104a80cc6211249405e1af840ca02b1a8c769501387ba0962808c92b07aa0a1a7f3cfe71ae1403e7f38d6e9fef3fdc496500d906e20d449d500b8fca0d5449550098ace154c7d0500791ce238449d50058d861b9a801c41512f6102a800c8ed0a9e209a7eecfdd12493ffe210840e9ffb109c0d284109ff717842994ff9884e10427edc8f51fb53fde169898305a93fd644388549fe715a433685c10b753fc62e085c512753fbe49185ad0b5e16927f6cd5b086e35727f5c70f134a1c327f4c1a5082d3f9e6b58eeb1ad93f962ab88269fc721a435d857510a93f862fc85f71d9d3f7e7c588b89fbb23b47edc5570c2d3f4e3a48fd29fb324a438b886d0dd13a262fa85f31d9d3a2e7458e890c413f5e35c8fbc9fab15b442d4fd38e8e3b3a7e8c7db0f6d3f3e2d989b50b693f3638a871712753f2e49185a3136a16827e4c8e311d224ea7e3c37f13060e027e2cef310b53f0e495870713921c127e0c9270aea194a7dfcf8b1e5d3ef63a187d30f753eee2f786529f7319dc3274fb7924a17bc47686169f6b1d2c7674fb390d215b47d8c8871f5f1aec42a4fad8d8621527d5c28b12553ea62f7892e9f4f3bac22a4fa5881e24ba7d1c923092e170c2d44fa19db217a429c85329f3f234445d4f9d8aa616ca7cdced90a7215c42994f99860a0c047684f978ace3e0a7cac8cb10e6242a7c9ceef1112239c4894f91925e231c4708f8c9f1f1c244e3870c9f1b22fc4974f8b901a203c7674f898e321c4c7694f858f023e127c3c2bd057e3b327c2c7851da53e0e2a9880f0a653e062de89b10b6d3dfe08281071da13df646d88d108253dee222840a9ef31cbc3998ece9eef102c7bac2b9056e3b327b9c70b12553dc615782ad1d993c9e3968f269edf36346ce4f159e2a2fea7b6cf1517f13dae78a8bf69ed33c545fa4f679e2a)) (q (ReplayFast.packedGroup 6 0x48dc8818b489ec33d845975237a46e3c1c7b28f5d1ea63d5457b52379ec22cca91acf6116613dbe6bb8f6e9fcf35a47f34fed9ab23fb2919cd571fd945266aa9148a463354c8a4502f9a5e40ba917cd2d205d44066959100a1f334a48804f419a4e3d0277dcccd1df53d0e6658f42a043332481090f919a940868108ce0a257314478cd0fb18753d466058f509eb330247ac4f5b980e3d6a87ecc031ec543ee7b390fb21fa300478c8c10a1fb43f460f50fba1f630b278acbd11e293db65e78f6c9ed72f347b550ff97923da27b3d22d1ece43fc5e3912b17ad43fe87f8be4a45b2ec4915cb9d24532e1c913cb73244b2d94911cb4f1e9f2cec7abd0f116513d7e56690e6a1e343dc8788f5f1eae2bbc5658f4ea1e343c458d50f7956a3d165478aa29e8f288c7a350f594423d1a7b7cf6f21ea3d146c150f5a1ea362a7b7cf6f21ee3d146c050f7a1ea3622817d02f1a8643dc69c502fa05e3532880d1011a8243dc69b5101a05e352a7a0cf411a7e43dc69a4f41a05e352277dcefb21f2336277dd02119c93d0e7a190f919ad3d0e8108ce2a1e743cc87c8cd2a1e7408466f4f519ea243cc78c8c18a1e743f46134f51a1f630d27accf591ea23c6460b4f51a1fa30927acd0fb18653d6e7ad8f591e3230527acd0fd18453d6e87d8c309ec73d8c7ad8f1918253d6e87e8c209ec743ec6174f159e2a3d8c8958bde9ec743fc5f64f6d9eda3d8c8958bdc9ec743fc5f54f6b9ed63d8c8958bda9ec743fc5f44f699ed23d8c8958bd89ec743fc5f34f619ec23d8c7a98af31eb53d868788b1ea1cf439c7b08f591ea22bc2873d0f116393d1e7a390e721e63d0c77d8f4122014886401853d0bd24682805d00b06b22482839c78f20e5444e2118439086a444a840d08112493dde49784451eed426676b80892131487e76c81690282048a892cca5194e430c892521d9db61b24353868ca4373b5c26684caa4333b5c26984caa42f3b5c038806ea42b249c33b911ca1bb3b6c86e50d5857a4352909ced7015602240375211a23a249a816c92f084240b27ffcfff125d40d676c9034a41f3b5c84c50a5a14a24ba841c925027e420a906cee70f121fc2905c0490096013449588870b653bbe7778912a0673bbc819503fa07e24aa904d109043d481e49782bb1ef53e0e76c8f829f2f3b647cb4f1d8a1a178c78e52059bb2379c17a520385f6256c17a52018f6a26b43dd51ff9c4a38b41bf51fd924605dc4b38178a3f724bc2098991081d40968129042a013203c8044feb9fd624aa8fcc64f124d47de76f80a8a3eb104c49751f3881624ba8f8c415125d47be30f8924a3db186c49251eb8c3a24928f4c6191249479e2d48922a3cb0b3c49651e39db61a32775ceeb12054786382892aa3bf3bb423351dd8ca2249a8edc64d124d47663b1892ca3af1d7c4964f938fb23e4a79bc5591e6d475676d823aa3a73bf448f84eaa3a31d8449651cf9dce1fc28e6c6ef1251472e37689289f1f3e3c49551c98e1e24aa8e3c7091255471676c8122a3870b3449651c185a224b28dfc2d3125946f616b892ca3773b9c1ae51b985aa24b28dbcee10ac946d676b806ea3673b5401851b19dc2056a8d7cee907cd46b60be8922a35705dc49151a99dba01b28d3c173124546960bc8922a34705ec49151a19db214ca8cfc1df124946760f08924a33707744924ee59dca08b28ccc1e31249465e142892aa32b169c49151938dca24a28c8c6e71251463e776890aa31b1bac494518b851a24aa8c4c2831255461e45f892ea30b3bbc4895183917224ba8c0c653124d45fe460892ea2fb22f4497517b917624ba8bcc0f9124145de07b8920a2eb103449751738a4a24828b8ced7099545be2908920a2db148c490516b8c9e249a8a3c64b124d441677784689e0b00e4494849912453d4e7a98f0515a22b4c5648ac7154204344908ab1156e2a948828a8b0a162a32782cf051562451c5508aa5220a2a2c0588a8ca2d3249c32689b90ca1459e0ba8922a2cb09c413b8ecca2c724bc47685ef217d458605c80b71d99457e3d989cb0f7145764908219009203da8adcb4b0b8e2d328acc3631d99455e07e8920a2ab3b5435e84a9091d454e2df8f1ea2a33e0474885c31da5453e4958283050e093c6e98ed0a29b21fc8a5c857139a2142880d10114693c167828aba9fdb3fb46b051499fda357a8a3cf05157943ce8798a60a1cf439c538514582ca059c7905143924a023c10c90eea283214442a90510dc2123a89fc6e9125144f60e1896d038d44ee34e8764a27334ec4408d3ca26f3b7c26a879109fd44d65cc862d173544ce6528787194d44c688483590a3e03e2897c6d704e61ed2896c5d3033a3b4c7718ed0a2572f548848bd2a2532e9c5d48b9917362e344bf8b84a24f318c38d8c64a24b1e2c49d51238c2e2492890c0d912c2035a88fc6770c954476284864aa2370f5c447892aa2330cec1a28fb51e6143667c490d91da5445e46588c7127544563c1877f1275444e45e87311259444649281e703c5443e1ea816107794436363910b89261b9a884c67b124d441e2738520a007400c4974f118aae16ca784c13920e13bfe29d853f1246081c01a81749e1b0a244954f0b8b0e16247674f139daa123a7a5c5830af63b3a7a6c7390e6a3b3a77cc9211e36256c0804ef586060bfc49c4f0f98c6) (ReplayFast.packedGroup 6 0x21ac89f4eb590ea3ad44184ea59d4a209a9dace051da14d464948f8926a14ece49288ed262d4d3e9a791cca7630a5476853af80e6484a9d6c3bf12713bbe4748eeea75716fc76953a99a3e340c68353a78d22478a9d2c07d26f54e8e6838d18a7432e6431a8b9aa73f10a47d3539d885e477a822cc89193232aa86bc9251f12435c8224f4789c2448a7aacaa11ea943d687a8f051e8d4e6e76f8f88a733310462b5397969617545a6520581ba03649028dcb1da14e5606e8dcb01b14e4e4968079060a3fda9c8cb4b03222d329c7cca50626329a9c6c9231da24acc01b9312a67f4cfc4954e978a9a20bc74b85baa71733dc68353899242023c8bb5387925a4a6448c8248a70b21a4837936f12454e0e03b81f722794e0677e9122a6a73c442ab9352a6ff2dc45bc537d9e2e0bea74ac9250a9647bc74a85baa6f704dc0df53798846105a9bbd043215e3dfa9bac10712414dce4089368a6e32e6431c8b9aa0ef329483b8ca69cfb3a0c73e91d0a6df04dc1c04eef91063bba9b6c86910a54dae8208e85210d4da634991e2a6cf4a647365365810647da9b1cb4b0b9a2d329b0cbfd048e2ffa9afc2411d994d7666192a919894d6e5fe929917fd4d6678280daa6af14d48d053558aae21fc78893539cd216ea9a3c625268d4d4676990d90d364d3e4d091caa69b12ac4905317924a189c98b534b95922b1c08881171da14d268d08ecea68f18ac49d5345993a32ba799c04f25993fb67f68f32a687217c433893aa68321fc788533f8d5621f48e4533d910a461299dc6291da54ce6434856d10fe215299bcb7917194cd6434913ea66724ac25088871ee54cc689f89c523194cbe49584a1110e471a996c4931d9d4cae2488f129d2724942a5862723dd3a6674c8e9323dd39b68c88e6d23994ca62139174a64f0f14887532589c645c2991c3cd07794c868a18559104d4b969728924a63f47cc2228924a63b02cc05a8ecca637467c4b7919ca6333b3c9818f12a62f153c8f753158cb615a432a52d788424b5a989c923235625a48d65311925a091418091bca61f17e497d92f91fc14c36497844520054a7e7c48633253d4c2e2c09146a61324bc2228ffca60f451c4db91dca60b06ac0d492a6a17b24940f4813f21794c0e2be85791d9d4c060b28ecca0ab415449652ff869a02bc19a52fda11245b473892da9ce747848e38ea11ce54bee2b9856f1d9d4be62498f12a5ef00d483e520f856a02cc90752f58afe221c42852f3924a07ac043919ea5e324b426788d925d94bbe2b79034a5db24b434e9292a5d73b4c7c486a323914ba63fb87f91d9d4b9e34a91e2a1b3436449452e589ba18a4971d019136647aa970c69324394b4e3fb92d2a5bf37346e880dea5bb11142239182a5b720e441d8ed2a5b31a5490e50bd924a46644af90bca5af10dc8bd52d58aea218c42d52d38d3248728acc36122b141f6103907ca5a323b449252cf925a4aec95980791fed4b3601a80b502be46ca965c13323454b264978427035642d27fecffd125d4b1e3398924a58b24bc22291f3258706bc0d68ecca58324bc21181a922e94afe12091d4a57b19bc32b91dca57706240c68f98a573084c8ee52b78282471295ad1a712e2459a959c189031a3b42958c07d23c9483e0468071241d4abe49182070256459a956c16b23654aae2809170a5530d143e5892ca54f09e413d8ecca54b3c1494e87c301b24a8e03e892ca54320044018ecea53f3f343178f88a53b1f1c494529b8f8624a294cc69f12514a5e6578cb1205632646418c88a52b09041219293925a1f0c8435291924e15a432d9180a51f249c2be850f228d4a362cf858d23013e560ff81bc9ddb1f1477686651f294a2e070895501b54a2603c80dc9e83345c7a0528799ea3422942ccf51a0943ce6758cc721e54a0e6548cb8a503321c64d527f990e325a93ecc6718f549ee61e8c52a1fb30f462c50ffa1fe43f293ccb9f176549de5cf8bb8a44b488c5c4522d96ea2e227b4cb75171d3d3e7a78b66a1e343c45a14f6796562d0a7b1d0f1167948ae5958b3ca2573c648958c689e3343ec78c8c54a1f743ec9158f631ece301287dd0fb187d48ae9158f69245a2f2a915d22924562ed2914d22724522e82913d223244e2e2a911d223244a2dda911cf4f24462da293acedb12561a9c38786d90d193d3e7ab8f4f16a53d5e8788f57167d3bc676b8da51ee23bc2878cf5f21e22cb2939d00b0fcd44b62e68195225949c6493857d0cee14143254ffb8af21fe476c85530a7a3fea937c6651dda1f2443988d7121549b634284f0a4d71a1426c5269912a12ca933c8f90a8d499648288dea4c7241431f526187ba015a7f6c3dd00793d162248144a1ef119412b50e788ca08827aacf55156e439c87b8ace9ebf3d547af8f45157140be8178feca46740bc919522fa45e48ca92fcd111a4549766878d22a4b7344469052599a1e348292bccf11a0149566788cfea4a732fc77d5251994632d2927cca1196949366518cb2a497328465952499902324a923cc5f18e549166308c72a487318463a52419ea2312278acbbf1e2948fe5e08f14a47b2e5c5d5523b972a2eaa91ccb971759440e8818b5e9e93440c5ae4f559eaa3d245494f55951e2a9a7b7cd751edd3d4e6b98f6e9ebb35d46bc4f659ae635e291bd237168d3c1e91b8b44a207))) (q (q (ReplayFast.packedGroup 6 0x143c76c850d1d9e1b4c4088deb293e37ac6f78fc11c12249c2878ed90a1a3b3c36988110aea24a443f949a9c13248c4a68205234a3bd46fb819b1f313f0649394970a1224842888301222252147e08f991efe44247049480a93f06fc10389230aea24a4434887f10b55276493850f1db21434767850912421444a31949d02ca37b449185812906527c4908301116a17942f781c1124a07a47cc8f7f12521afca5089211da23dfc6e78dc91ec55286a5086bf25ce3c5ca4654a186f650ec16291e301be487478b8dc31e19527e94891810cc606faa4ec12f2389526e434885a9c13370c77c51119bde37ac88854979bde37ac49394990cb6197c888d435234637dc7cc5499841e06faa41d1090ce2520aa4ac07d124e115c22e83eb07fa0fd4201839d078a248ca4a91c506065264723911128fe4c1c28885091242513ca4b8e09042a382c492946b0385525e4938ef90ad246043318127292e4a2aa4cc3bf1de9525e6e18f98a8ff442433b86711242520ea418924a22317942f789252222079c70481c2a833249c884821928324c1aa4acdeb292a0f1449189270bca52147cc89270cb617941df947ea92b07040df8e0d077e3bd2a49c927116e3ed42b991daa923249ca47c5691f71523696c947aa9174a743e191e4a9133b3c7c586a9290f1afc8f152df8a224b7aa35d46b124d5216493813d28d62492a3ac9270bca233c3fa88c328ea3e62a41c08f21dd5206288937501c14b466f5921f25a151fe77a811322d251f649385110a123bd4a3e89271b864a2c7068e09252215a43388925035a11148ce808f124219dc2848654a8fb3be48849290a8f724ac786918b211e25448af94798a122482a3bc671251d51d609e92d0a8e74a3c7675471824a3e62a37c7f528db23ac46153758a124dd2a35c671252151a632d865f124600dc06d5467827246928d5c65b0cbe46aaa32cef91c123bd2a31c50f1f695186a2d8dc5215e3b42a2fc0b10a1624827e9c8eb1fa6230a992c503264951764769182a8b72484082808522ad516606c8ddf01b54c8e1df9322a8af2d2c5a68195033a3b42a2ac353011e0bc26fed1671bfa46aaa29c1bf1bfe070aa28c4ab22d9513e084810b127151367178ed0a62b19dc98a52c98d9a3d3a80bc92f0842405a7efc92f11da3f7aa25c92f28960dac9649092a89724bc21391f523e206a47b852c99ee24b22a24c33b068a1eec35c89289ebf3d547af93cd1561511e28285731e83129497c51c3a21219c48cc50f3925a43cc8e1541d925a01f4a0e843521e7262c8f25253884e47927a7c7db0a121eca7b1d025280e3cd694e900b06321eea7dcc5091f71404e7708ed2a4c349848098f351b463ce287ad2a125cd4fc6a1d93f123c54d869b08b3921ea2a847b1904d27d63d3a9aed35d24a54fd69fa935d21e544e689c8f40a0434d748105235a6c248d287fd35b21fd43ee9b0935b21ea43ec62c4f5ba6b63d6a914d36121ea48a45dc4f59a6b63d62920d35b24813c1e9b08f069ec34d847b050f1a1ea4d848785237a6c248da78cd36126b643d478c5225a6c243d49125227a6c243d4913512ba1ea4d849ad912b18f5511687a93611ec5510e87a936124522ecaa20d36121ea3d3a7abd36121ea3d5a7afd36121ea3d7a7aad36121ea3d52911d36121ea488c5c7522fa27248ba817d139205d48ce89c9232a20344e488050f9a27243e292bd3f524ad49569fa92549e874d747a14efba6ba330477d543fa7ea33b2a1ed3f519dd50ee94c8247125950e6083803701c150de281874d0f6550d68b38dcd2345447e88f8926a86724b4767942d0d26421aa18d04b174d50be06f894d01b94da63539368a3af475c4e291d0a85b1cf439f8ecea85724840579156a853507ca13ce271da1509649584ab111a4782a11cb9903fe2e6aa10c5ef1f81507e184830f12715076496807d086a470aa0dc92f0bde23bc8c154198bde2492a0bc92511da155c8f74ff7925a0cec7fb5045925a32148159044a0af249c2f7892720ae19cc4db864aa82b43d49b08f5722b64132a09c20701b15046367940f8fa61ef2a06c07d00fe421aa05c6c528131f0c3da540781b6254c06f540580ee07ac0e353a5886a4e92a01cc4f18e2500662b8c3718814ffe89c8d0d2752497c91990f927fb3f9c918900f27e54fee8f489bd2245440e43e88270d4e440a7a3c6730bda3d1a881d3f11e1621429f8c6b70d7a3b3a9fcc86110b13d269b08f4927f22ce49fb93f122054fe67839102a7ef4e4459253f599ce202c674536195d604e4576535ba6b64d84496535da6ba24a29f9cd7b1edd4fc67b092369d4f24a4249910d1d4e44fa9f7c92f11da20147c653ed8a0e128c97c53eba2b62c9a9f4c923006a0f149f3c13722cd4f9645988ad104d4f8e021803323654f861a0834312714b2e0c492caa7bf0d1c19a53dda53a0cec900533392561c6499953dba7264c4476853d992563dcc7488f88a7af23b440288c2a7ab3b3c7a593d0a7a7402c3eb82faa7a3141c2518f12a79f1a3c35091e2a79b2b240868ac69d4b3a9441753cb8092013c49087db12554f2619d83349f373b3c82885551f354d9e49487c326cd4f1e06880c923c94f1602593bea7871fec46153c1910e47829dfc03523654ef68b98e6722dd4eee019804123654e164309384a77321a47ea53b79252) (ReplayFast.packedGroup 6 0x531e496807d237d531649394a3124652e48b4537d8d524df287bc92302ca0f140968fc7238a37ec7689435041645a2978d49508c60fac20092f1114a43dc97888a508c6502c49450f7925a24a436287b5253a01f48df52f19c9a3924a4a8463124e0fd4201840107d60ff4978949508c60fac20088b721ee01f4494940b0d8a53048df50f7925a502c49452f1a5e2248c97d91db1e5e1cdc87b54bb9c9a3924a5d89269e5f24b403e94b8a5e3059409591c50ab243dc3a188ad10563c5c90192711241530e3399122a1ef3b6449388c311d615f488f94771242249404790f705ee0d4c49554bf80a24042a60d29d0f69444678b94bd906226c441550f79c9252cc36787b31e9e402c4909471811e0bdaa4ac463124e5254a3890f7297a3f844968737281624a2a5ed4bd21ee51c42319495125a1cdc76c892707d60ff41fa84031252457ca0587c31d9e3cc4888930722125304a568def2152476c338948d21de52fca4c54c1924e444498394c1125a1f0c39b916929862344a4692f1099e421c7978922a9874814a4c8ed100fe389c717908b06f953063388924a97f3bf490c54ad9256249c8e28671291a19dc49290711242074c08394aca22324b439b892302ca4714a5b90711bf2528c103911100fe233497654b7925a1f0c39b88d1296d51fe0239024a97b51c41fa8403297a249c9838deb28fd52f60958922a94b023c490511192460f14a1a942706f552de97884cf210e3cbe1e2929906f552463e18928a8ef51dc49351ab808e3b42a5dc65b25f6476aa53c5e511a2230a96fc5ef11da230a7ddcedd29570c3476850f78da651c42319495125a1cdc3da87c3125151c62319495125a249c287850d08020fd428489211db23b3c39b89290d7e1f0ca3887baa8fb1a4c4945205824e07a48384dcd8ad2248a718cefd011e438aa5ac353296951d609781bea92f3b747695471a0161a4c35f87371f164b848f1892b0eea3c5ca5ad45505e2527677e90e2a92b115c22e83eb07fa0fd4201807d292a52741d394b51252249c2878ed90a1a3b3ca3186bf28e237aca4b947526ea38c47238dcd0a2238349028f35272937360e085e51b9a0814a3e89229b9b249c9ba943529024a446e690f69c6338c49508ef5079a4b644954e31870238c477a5475a8ea52ac7cc5471924e4714a3889270a1e3b642868ecf0d7e1424490851128c64dd47dd89270a12248409589230ad24b7a7ddd48128724e546e189231e6a15a4a5c90251e3624948848fbaa8e351c44918f99295637fc2f294a6a96b52741d3949500fa118c22b845d07d60ff41fa8403080224a4a5a94bb291a248c01b91aaa97752ec6d78dad2236249c2ac8deb037e07048519169116a17bc45788b7124a457c0e9900b2946209c4918f170ad25244178916b12423cbc7bf94b7226152ee09791c4a96b249ca5a94bb124e45a4a46865f12464444a5254bba9563e6287bd1091dc9519635491e2a8eb37ac7cc94751bf60e02902d3750a1214447068e0b2902370c78d52df924e06d485194aea96f011c4954f39919e230aa5ac5e529563e62a59cf290fa61b3c87654858226080c06b51ab924e248c7b194a30bca46ac8b44e099e6224aaa4ed49500fa118c22b845d07d60ff41fa8403080252741da8929293a3824491948529663e6436b8ed9124e52d4a31850f0a1a3b3c79c850912423e649ba850d0a1e144418088710d2a43d478b94b725be481406f8f051b86373c8c894650f8646bc1bb90f29e733ce4162943b0a1224849ba850d0a1e144406f8dc31b9e3e2c90e91e312563c5c87b4f39825e0deaa5ace09124652147cc8927296a041c490856929723ee2a5ad49d1c12248ca4294b31f320c0436b8ed9124e52e4a4987b3201652d449394911242023c49285ef22d152d6a5a82f0a1ef0d4c8cb54b7a53a3cd43dd91cd0dea24ac023829f232d52d676c89272972524c1708f170dae249c3da929d0f8643cca1d94b50cee52daa5ac6d70f663c5c6d48da1124252d4023827d04fe43dc79c54b59242249c89893070bca15a4a5a54b98cb604bca4c54b7924e4c1c2fc88b50bca478c97d94b5a2d604bca4c54b39f321b5c493874305ba0b8c49494b305d20b74288850926ea2484821804720d240fc49554b39e521ed43d9892b253a1f5c4908047232e373c14d912104063bd281fc7d3207d52c640092e6a95f249c8e191810bde4666492919912b2467aa56c047226152a60288920a94f249c8e19290a90b5214a55c127238a37e40e05485924e1794a42947f25213826a4e86d71db2249ca5185e51c123d8ca558037124e179476c8deb234a5234a31850f0a1a529c7678f8b058a24a41bd88cf0a861a5487a88712952230aa55c12d23893826a388f99238a37eca4283811c12518ca3a54a99046206aa53c51126ea50baa51c12b1bdb081c0df54a5a8e24712a50c12f06f54b9e35f92e6a93b249ca4e94a1294a05946f689230b0252340df86632922528c8b554a5a93a528409791c4a947520c490548d924e179432d91689ec7065c0cd8ef49f8321fca4f54a1924e5284704865b1f8152866f58927037e428c7e082071245382649385e52222197c8b44fc1924e15d48ed88b510fe24a4a4fc6c32771527676c89270a1e1434767949d1bd62044369949f0bca06fc103892310fe4ee4494549f924e)) (q (ReplayFast.packedGroup 6 0x53ec85d89270a12144449095012016455c821910920d2253c4918925124e15a49a0550193220ffc1f494f7124e07aca7d8de1124a06fc85195010f760a9449687c31251541e495912712515416631898918c94fd614c829d12714346868829d12554a0e94193f4aa03249c287850d2a02248aa81c92106a601448215501924e1b4c76785eb29ff249c2b494fd8ce24602a7dc3e907fe41c46f08207037d53de39d94f6a9f33c0ca7bc2a5125953d6493916b23b644244e1919ca9e70a94496505f8d8a417aa78c92f22ea263c8fa54ef92561f6c25591c6a9db143c2869050a9d724843ed916ea9d3161c4048850a9cf47ac4d791ec9e5b21f479654e59c563b42a71c1bf1bc20712a70c925170644d4757cb8d1745500e21a807d03913d7e5508f5ea1cb4394a0150d38f8624a275dc037031a05faa5bcef30da6478a9b2cf7f26c941fe0f4907ea5ef0cec05a92f69fb73f6c49254b98e821d147674ec78e8a13948b854df924e3b3c7f0850d228d3f4e2848fd2a75b0f0c9d65129975244a45c18b8ca01b1f0c39b940b20b63b3a90cc2a5088a42127e9c7430fae457a762c92b1e1a261482752bf84a20a8c95f54bb91d64292a04c7372811524e80587db1b894e869d093711da553362b59154a1ef083c7dccfb9124d51b67c5946ca5471f0c95154919b9e374c06b54c98482533c94554dd811646d2a67c0ab015a3b32a4bc3911da2210ca4b547ba87a33eaa6dc08f298d5256a4a8463124e0fac1fa8403080224a4a6d947b299e53740958922a99f24a4a6794c928f610041fa83fd07d6118c493949529b6524420190f7125251eca4894951db2118c1f583fd07ea100c20094cd0e6e24b4a498ed91f6a249c49494db2976248c0b291c529b23b647da85590d8a1d0c45289270f6e402c17b82fb1e2e4f947628fd312421f4495e92192019524e03e94992946524c49150f7a1ee537c8af900b1db2249c98391091d8e45a4a5c86590cc252dc03f892d28163b3c8b88efd05ee1f343bb877309ca230c4928ebb21a624ec7578826a9bf248c0b283c507020e441c98ed1006e4abaa6ecdeb124e4c1c33b9483124143de76c89270e6e24b4a6890f7292652de03e94b8a4331974437918e9fa73bf404790e2a99b5324a3d840107d6118ca4a8ed9299a51ec2318927299e10041fa83eb292a536ca4884031fa6233c46692a3293245a27e9cfd322bd533676786c529b21ed27e9c8c31d8639248058ed9124e3f4c96f82f7124a3bf40479171124201fc8b487d12932197432b900ca99f1fd4200840307ea0ff41f58463124e5254a6d947b299222cca678ed90d8a3b3c09788a3299a248c1e2837b070238a490c90f7296d533ea3d8463116610041f5949529b21ed2a64d47b08020fac231949529b2416aa3dc9270a1a3b642878ecf0d7e1424490840107ea0faca4a947b28c65324a678926a99353248f154db916a22dca6c94d70a12143ca3d89211fc21afca6491e2a9b31f0c9519110a9af416c3da86c51fc1535603e908aa9a7143c2868ecea9a324b412294caa99f143c2868f8aa99b22d445988a3292a118c49383eb07ea100c20094cd124e14348af9169201652e403e807f125a475c8b88efd0ed60bdaa66d4cd0a1e3e2aa66ced9124e45a4a5c807d00fe24b43e1940b2865531603e807f25254a668bb896122f1444694e87c3237d52b6493850f297552464029490a153171c7c0549188020fd41f58927292a3b64a4894630a122484287850d28f642a2797c5ef11de230a854ced91d9e532436991e2a40b446c4758830a9931aa4978cf17240551ee2878ed90a1a3b3ca1d947d2995531e17b898505e952460979491298e51ec76c92f11f6a525449383eb07fa0fd4201840129923b647da892707d60ff41fa840308024814854948d1e5e22bc7f094ad22220bea797d1db1e5e526494c94c52819481676c8927238a156496f8925291a481483854c9924605948e292190bca230c47582fb1c3a45a410583c520c7468ca1a9062a433248ca51807d00fe24b4494929925253aa63648f4ea95b1aa4a5e5491a98e51ec23192f1292a0fac1fe83f5080610040979491125148160e982f711d63f4c415937d1fc152464938ed91f6a532ca48948d22be1f0c82d8f311fc2230c9839205295a0e74854837b23b61a7475454ad925623aca5692189d535034a4c521985f6093c7685491a9963b647da892712465244494905b1fc23b3c46188eb05ee45a477e820b24323c740df54cb925a46f44aa91c0a98f3b6423192f11f6a402c8af8928a40b48144768924a8f73b6423192f11f6a525422b845d07d60ff42018401114e51eca63900b22be24a2a63d4c711a2233409790712996249ca6392991db23ed475488d1025e01f4a4c91689d5323440979071118a2324983910922d215a488f86710cf219b4a5c8921124a01fc90281ed03ce53143dc8f31219a24ac754893b1dd2513c49c94c923760304494915720b63bf490c8ecea997248c0b283c5040e47141c094351bf2532aa3dc40307d610041fe8463124e525497888a7298e2344466812f20e2227c76c8fb506f60df4494839d07360e541e28e0722be1f0c8e289231e621564983882b295a3b4478b8e2d28f5532e7148ed0a993389414b8ed0a98b1f0c49454c7925a531c4aa91c1298a233c122948d21ed) (ReplayFast.packedGroup 6 0x1eeaae7c5d928d5567e6898d15108a567a787cc6318ca3c3c9d8546f919a51baae6d4d70bee534a88dc5bd0b7641a488d9188ab971964330893a9f7f154c7df55c98f8624a2a59ce4b1c92143ca5955c79dc63b4a98ac5e52629571603b80e2a39f44548e755c39c020e0aae0d4d322bd56fe49385ef2b1553eea7d936580ee4d92ab0c4a32ac156f60f681e7127156ee0419518ab731b0c3e19200ab6f083c8c04f0d9256462c4a88f0cab6b195c3369180ab67217443b885aa74733dc9d155b198c6423463255af8aaa4682ad6c6c3281156ae2868f0aa7af177c9eb4f278d9a3c9aad4c92f2ace460aad3c08f069a0bc2ad2c92511ca18ac8f65237978a083c5e15257a4ae48dcad18b40a46f48dc5ac55a396962d344bb8b38ab4331e463b82a90e7624b2acfcd13292e3452aced2a12691566e21c88cd237d5666495824f05f638ac7d555978a4e14a476955958e360a54495559380fa081c0df959192f206f2ac7c9231e0a081c8d652a59252463495291cca9830ceca60558d866a0cf419b8938ab17249c3388581228d56263e1929d2222389c8f2532b8d8a4caaac3c6c30fe621fc430885aab0b059c9e24ef1a99e3bc2ac1c5010a0a3b3aac0c92b00a20d3c8c4557f831e062c49c4ddf9bbe3794a8b91f6aafb24841a68dc4aaf72c9c7b3892316aa2d5c9c88b39245555e634087d911e64612abbc6931e9a478aabac92511da177c98b933b23dd55ce7a585b2aae332ac6569133192a49fa7eac8871fa955be43f8fcea0d312b48348920aadb3c5c8c4556b8aae21fc413556980fa06faab3c2a90e6e24b2ab2c4a7094a4622ab1c4a7094a413aab0c67f1e21557e5cc81fb1735557649691b912ae46f2aadc87f1fa955663399146a47324bc21194f0a47b48f491c8b9917362e445c2897f1705555e15482a122bd55563e187370f79412644690489ea3368c6d48f2104a20d2c1784f5ba8be476aa1ecc6318ca1ca4494535da6ba50f277dcefb2879495677d92549ed73dac7ad4f079e0e2d6292bd23716b550f6a1e9256a6b750f467e4f599eb24d6c7a88c4aaaa73d6462355519eb23112892d02b125a41dc2e885cf22494bae975892aaa9f179c2ba865b23b5553681b892b105e20ac4488f170505552e08394cf01bd43d672890f4aa9321fc40293b8a57f45947669159257d4b4639b94a6a56324b421a92b09be337c496853ed8ad64fb2a10d421124d4b2e9658922aa8f03cc6db80eb25154f1605693c4a827124c24a941312454da635b9368a6e71b049b955458afe249a82ac69320a94c7e2f2892f0bce176498f52bda57a249aaa1c92f119a1fd445d52e18e6a4b8296cc7f725b1443688689289de3367c7785541887223727cdce531f35547e024951ea64b1d1499254b18e9652c2a66c4932999525e1c99496aa7f0d84151824121b9475e8eb892c9e8f3d1c4924eef8fbe3bba998d33112514c1e9838926aa7b178429c856f23414b4e39a92d29e7b01fc79e4f67a46a3d9aa9dc2a305f954e6490808322ad3b1e2ee8ec6a7f74fec49255378daa1b4c767553591d645faa99c8d122f954c6477917caa5f17948bd552d925e424c8ba552b8d3a24a27a1ccbd1e8554a63fd88cd22fd53ce29e91a0a6a3201449755279d4a3b4a8f3c04b2085544646b918e9f471a949aa8ed2a1473e6c767552386ca0d9c7664ec7899e3b1aa92c34f06693e6e7278e4b0bb63e6aa8ad515135a2484a2f9525201636cc6d88f7f010a542e4909157129e410aa92d515135a24848058db31b62249c2888f7f2a4a542ca918967124654544938511135a04e42b4892921463e8c287812f037624843cb87a51dbe54444d091e70b7e549c9a894f2aa4f24ac0258f74aa23248c6d889211b663dfc493856912523e8c76f8fcb232a3c142df80df1da65444a7f950f0d1e47347c4892b00963dd2a88cedf124236c46d98f7f124a5444160892d21b224ac0258f74aa4b02148214feda6ba4952a91d5150f4a24a4a8581371246548ca85813707fe0fa46f295171bbe54544d6900b1b561174493851122ae410c03b93832a2203847f69208aa4721a42b6887f10a93fb67828db71fda088aa8ad50b2a2a04dc49155218d8624a2a8fc0ad02be4efaa8ecf57288241349c88b38aa373dfc06e55199242455c4a89026aa2f375c6ed81c2a5ab1fcc43e92d4a04332aca1fd43f197640826ecc9271b6636ac8b591db2212270c8408083124953ee6f194fa9b73543c8a3512fa1a644baa8ad5152a1636e40dd83f107d20ffc49385751bb25424a888924aa2b36e4a8581bb07e20fa41ff89270aea53ea98dd31b124936e61f483ff1bca0ffc1f48ddf00ee36e26f2cde31bd2070a6efcddf1bca070a9d5c5c3275536e64c894f71b721ed436986d52a222494493950f0ce24c1aa89c04b1f5536e6a85812f07fe0fa494e80771b72544c2ba8926aa2701dc1f883e907fe53ec6ec95092a2224926dcc1c31bca035c06e8db91ee954466d98dab20fe021c8fb550f8bda17ac76754fb924e37a46ee94fa9bb3249c6f28dd929f7070c85194f4a6cb36cc6d88dab20fe4d92a80cdb31b624d2aa85c92707fe0fa4a85950129f6248c49294e30aea5422a86d4f71e621f0ca79550b87d20ffc6d98dab20fe41c2a84c92721464d068b589c323b554061f483ff20e20ffc1f481eb1bca)))) (q (q (q (ReplayFast.packedGroup 6 0x19bcb6856ff92420d3404782f2ad375724a9b92010f761ed4490900b0a1e1924a69885b2d3624bc1d28397026e5adab4dc08f2d3659bcb678137280a45fca1a91a3088e24a470295771da23c5c71782f2adfb24bcb67917aadf3249c49788050aea21fcb7c8928adf74a64490552f925e2344a9756f990d21b0c42d56afa12e5aba80bc92f0556405ab7bcb992cee2e6ab58ce4b2d61461633c9184adeb249c2f794fea18f249c2ba85e523b542f685e90c6ade723848bf56f1825e4712b77c6a1274d526e35d949aaddb15448d05151a2a63b4c24e91509ef70acc7bd56eb924e15d48ed56e9ace2476ab6fcb392dbd5b9e8579080aad71aacab556dfa88a5b7ab72d10127f95b46b6885b2adc732941868ca6adc3218435d885aa8df1cc4a3756dfa09a4facb3956dd8fc646127ddcca5194e4e3c7dd9076acfb04f4b3e56db9c560bca933d2670cd1421e34e9086adb31a6435391e2a14b111c22290a4adaf17342e98ed2adab2e64b3a8b9aada74b6c41890370d46153c76956d18ab239be09591c49e5b23d47964e679cce39bc2db5329925e0aac99456cf826e4fcab59d6b31da55aa601996a8ad9b20fc420893aad635ac476756cba056320a87dcf7521b948c6918900ea4fb24bc20c843d23e9547620c841d1271590621c88d906f54fce21c88cd06f5417682e93f2ace759ccb20951ca7ff41749ff5361ac8259cc9b05415ace65904a0a55a1ab4249f291bd6732c8248dc87d5229ac8259cc9145249ab424922811d5a1204543c6b2090f0a44b5904b399224a44f5904b399226a88b5904a225443ac8259cca215441ac8259cca204f57ac823d5a7aad6411ea94136b39904ca44759ccb2092229e9359cc7a48b6f17013f9e82e8fe6a01f417480756c9ab4231f2b63d67316d95b16b398b6aad87568463f56c1a0d24092b5fc87f0ff621842bf885aad7b10e4211917aad7708040c591a2ad7315fc43087fb0d76407ab5bc80511d645fc852843906f55ad6785885aad6724ac35192eb13463dcab58d0512bd315544134e0f8a7204e470795e8ad5f24ac3f084a523c1383e7079166ad5b24bc20c843b23e15aae3558830ad5300fc8d956a7925e47c44be9174a677189c99d56a5825a4712ab5c8f52ad55a8e09b842306f544ae09e91c49c770dec71d837e9e3359ccad096411e3249f4a82912aa7fb417491993fcad43412c5c1569f925e400c0d48f74ad3b2e945b8922cad3721844945699919a01f449656978fb65a5636687b6ad271f44ae55691900a453293bd2771ed55a3e3ed95d0ad1b20148b1568ba5f64be2b44c92f119e54baaefc12f2bbd56a68be89db2b515a1eae88928a8a324843ed9450a9cb38bc7038ed09ba7379c6e994e4ad0b0d44882568389c2598ab40c9290d8642da739d0891ce559fe34e9628acfb04948e25533925e1cdca99567b826e577aa82cc4d2a0a313a82ed05d1ac623dc6b2505da0ba2492894cb93225152fea5f892aacf324bc4029186a5af1084497843925ae277c8be56778c5a07cc492567583fe07ec76852b7825a4adab39cb612ce22d8aa18c925170a2e44a185671924e17c40d38924ac5758ac91c5631925e58c48f9566f870625b41bf566da0fe44f2b35d2a9125159a66e88ed0ac1f32acb075667888a58cab32d47b1a15598e36486cf1d9d5986497835f2cbf24bc2228ffeacbb3e648e0565b8afe4532980c1672601596693c90feacaf49fc941565589523dcab29c6a31ee5594617c895f05f5593e7cc82a505b159365b8904b16f23abaa02c1372809592e1af842326dd50161039404ac9359044908ab3279a3d5ab23c44522855916097921eac8724ac1ea827323113d7e7af96419516517c546563f96f62e34aeb563d89561f84388563b8f863d349005639aaa2316a80bc42106be405c4be91f0a90f1d04a43536f878a4dbab1bc6c10d8e3b3ab1ac1372b253ff622282a5084e3e944cb8ffcac670d7c23182b326f158c64ca90b4ac5f17842f18eceac5b0d7c91c562b8be2249ab14c92d0f864102b13cf7f29914fb636293ecac4b139c3be56239fc2249ab10c5872341404e186878d2025587e49180371b8e469ab0ecf05239557d608395f4ac372014b0a5619924e17948b456179ed62e8c5db5615a5ea249ab09d45f253a0c84798561185463b32b07d43f19ed5836178898b05e5582e78291caac0b58148c15609825a0dea6f1d1e51bc646f27b5d2371ed543fe91b90fe9edb48dc7b6523fa46e48fa78ad2371e293c6691b8f18a25748dc8955607925a23448435605938245fab01c43922fd404e8098ed0ac030a8caffc24d23a957f6402887d10b157ee05c8049236539ce49587db1ce557e620f91deabef3dd47d255f5806e4a2aaf9c2a90e7624b2af8c9270af24852830c6c520c157be0ec81d3227957b617d8ddd05e157ae7da8ed9257d439662e90e4abd314e4a334f9f925e1cdc7cf55e7925e1d0c8c155e583560ae40459216a7e7322464f92511fda49649178fe727e6403c91890f91a3a342ca3d8f43195e4a5caf1d13319294dfe5d39129226a4dfaaf0c92100a23be286cc9291f12436424b9330abbf10d40df55dda0de2054405837aabb72494338950f1d9e154480c55d99696175c5a64e91895619dc74855d7a0962e8aaeac6cf09524782ae9c82713ae20a2ae8c7c30d72) (ReplayFast.packedGroup 6 0x490678a92409fcf3f9c7ae4f659fce3d92b61d6c324915f96b618c8ead8f5b0c6464f079e0e5b1a92bd2572d8d3db65de8f6cad8b2d5cb6257e391ee111c492511b9e4a446aaacd559124d5bfeb7f8926a7ab54dc9ea57c7af8e249abd0d7a112595e9ebd3892ca10f421c496533d8d024cf288ed11d124d5adeb5b8926ae2321f4b8856d98fee5b62b8fd71f1259591eb238924ad775aec49155a9ab5224ba7fecffd125d599e0d29666a9531f4c495900b0fae52a482755d5abaa24aa98ac509262955e64499578a7e3394472993f0a1eb393487a4df1841e199a95bc367256d5e6e22c979aa9e71fe4a7955e581565792b00c23d2c01573eae78926a88f1af4a234df39be637c29b9c73d26e55a762f587f90aaa4bba79dd0691e753cfe09c8f3ea1bf437cb4e56cbad964112a72cde929c943fe01b8107031a01148d45279a4f243fabf0c38b071a3dfabefd0891f115c2eb859176afbb1b6446a8766afb71f0ca0753b99242513c9dc8938afb315fcbe357d79242513ca1557d5924a17b427286711fb551fe490810728fd4d2e0389212af2f2b24563979726955f4e103937aafa3442478d56cdad9a3452a61c92509ce530abe7c42322e95f3610791da9e5b155479657cb8ce64ef2a21d44321fd5d36ba68d12af931b34428518591e24612be3c6710bb2451ab1fcba324ed437e86f963e9ed704e40df5229a4523daabe2c4232a4645d2be1c7d3267d5abe49586ab2d5d5f0622290bc9ccb399476757bf884253c2bdec7d72e015eee2a99220af73513c945537b88464deabdbd6372dfa3b3abdad04d1ed149e6912904b24f15ece3e186c30f755ec649288f509ce19fc2ab93faaf5f57d47cc57ada34625348d2557baaf65b12b64cc6d2d915eae8849180a1bf437c5d157a99592043c563575386a65d4abd3c69b0f1a58a2bd2c38312d20df2bd1c7bf0f9e1eeabcfc921011e5c34834979eaf4313543c891d6af3f24ac17894611e2e3b847c48f72af3b3864178579b8796107419e821123bd5566ac19558aae701e4768514ba0a2452a731cecf1cc655cab18c92f056658c2bccd1090b755d9ebb38920a1bf44d45c2560fac1e43fa814cd131a2a40a41c9839121bd5e5e7719596af2b4a64490570dae1a248295bc15d256d5e4e1a694709e6f08648bb5299811e086494c4f4587b63d1479b55d7abae2492bc8c39107055e3e7a1947b27fd5e36366976eaf17181430391d0a23b19cc88e5789a6b6342ab07d74524f1417682e8c89252e344c68a8c991e860e4c422947b1f76583c9ff54f38bb653cabc3c37f132a0de2a12c6a728495e1621d8fa4a92f2114a4b578398ae5da2bc0d45f228d5dfeb4e904b17455df620183eb037d5deea2f9146aef300d476657778f861b0c3da577586160c4449c577397763db2809c31320255dc65aa96c4aedf21544ec8850aea70ae4ba9576d810a0c4c179576ba25a2d32bb4cc6b2d9141d683a892f100a249cb2d8928aecf08647955765a8be56b280ec1a5088a407290dc4db24355d8e490938d1efe5c52bb0c92108760bbca27950aaebf1f0ca698f30aebb48ac826575b835206ac76650759252249c491887f0d8615fc83a57599bb637a4a635757a0160c9c3dd572383520ffcb9157559e0a4642ba9c08b05e14fe635d93f8aea325e48cd574f8282450aba6d7211a295d2e8b094dcae9307044b381c2ae8f41345bd55ddabba2152ba2d04d24595d0e15097419f324312b9fcdfb233d50f66318c65287a1c9449d50cfa0de2152807cca5194e4e3c809568dad1a24ba81bc54f108a40da8a4d149201d404e3c890129e973d2c867573da45a5962b9dcc6b2d923222b9cc1cd039e0bc2843c8cd210d5cde3c88314ae6b4d4c74b4dd39f56374c1795733adaa3b8c9d0573196962d34a2b8edf2dad5a765bd969cae5f3dac5bd8bb72d3b2e0ca708b8d2d395cb664c9020a18b0bec17b824f21895cae5db8f6aae5341345bd8b8cae4f09441785725811e4572b91c1ab07f6549c766501d9016201480e56158d9a5852a93c25123a93a5e74b9526a0eb214442a90750fe641bcb51533d91e64cf2b90c39107263b429fcc7f310fa4fe2b8fc69d119a4daab8ec21522ad5c6e8848671290624944bc808f23355c66a698f26ad97322c64c95712d9632aab8bc5090fb65c02a79c55529e55c56042950aae27560c76784a51e255c464029548ae07201c9b455498aea526a9dcc2171e35588629b85492c414ade0d692b6adf3249cb7c83a5072e0ea443f93b9125143ee87d8ecca7af23449eb53b98afe561c36196a30846248c9dc954929da53c40d297032e1f19c4492570d811e4a62b85d109228d5c2642594ed0f695c1e3e986cd0f755c1624d932aae0759c48a34fef89263fbc97c54a188465282b80c7c30d861ef2b68c8d711aa24eab7fd5832d6f19dc88f89bf22d55afe61b8f18ad370cf48ef552f900a23aca5355a1a4f65682b7ec69328c95be61d28397125e2014b7c89232dfa59c4b7c8923125e2014493952f040e458c49283a5072e0eb443f85f90bee5a6c49796f9124e17dc2fc880522c62494a978923040e0e941cb83ab075a21fc49496372d7e59bc9f496cf026e50148bf943523465adc2238e051da238b47118e2f0afe216c432885d2dfe1424aaa900b0fb61f449e9892b1f56401c79083d520d2)) (q (ReplayFast.packedGroup 6 0x626ec4d8928b13b19ac8c051bb821646ea956c1a903564ab476651e9a3d247b44e18924b137462414786b90e364732c4cc1ab242d6256287850d25cd377e03b8ddeb0ff0d7cc3f583b9e2e60ec8c452d58d9a4b52c3fd87f08c661bc2849896aac7110449c587f86be61fa8e5d2f920d23b12a81c92913a21ce47a6905f221561fec37987f31220edc91c587fb0fe61bc39d873513a21ce497d95030846624c49285091e0644742f59536a58f1cec2119893124a1ce439a92fb0a123c0c830911caa0750ec1ea900b0f3e1f6ca818423312624942849897223a543c49492c710e2442a963c9290846624c492850908ba115c963911d2a123e942ec950f0876124c97c91912396558c837829921a20a7cc4298951271625e9639238b12b4e0c7685893834a11147d2568588825a12c48c1a903564592c47c20f01b1623632d962f23b561fe284977712514b1eb3881a5258e4c1abe0d7c11249540e70e8e25211d3abe5bc8eaf2e55622e2f5850928164184b1d5887834a108cb2295f6a20f19cc88355f7888a57dac37c35f0aea61bac3ac7c320be5d5ac37d86f1251621609a90711c0e0e02c37d86f310a61d449087370f86621c36b87bb2016622c88482192a05622ec3787c30e6e621c36b87bb201661d449080512df63bf4c3b90e2aa0724841ea95e522ca05a40d48ed929a6517c49080510e6e61acc3e96f10ab204ec7db8f7f1dfa540ac43d86f310a61d44908353310e17bcc4591092302196433087c30a1a143c028873728760f547c592df118a61fc78b957729a61b0c43494212b5e164c378588bb0ea2484028835330ee5bec77e90e2b1133874712828eb10f61d44908051124a0864c3b55bb92420414add5885b0de56b44945883924257947669495020a0214a815881aeb201dc08280851bca47dac3fc7c30e6e50ec8c495d10d723e4c7e6906b10da4732c3ece1d1c4a465ac3dc1e930e14d5e2a49356b0f338747128f0cb0ef24841a9970cb0eb61bc28487372eee24a28b0c92100a21114bb3808f1ea24582c39c1691d9961bec378928b0e304d4838586facce24943e182730e6e50ec43486c3069650848e64f2386960cd2b49c051069e560438d828e9c73248420b90711c724ee410e8f1b01a2032c0df54218d8621a42ba880525be216c4628eb110f650842ba85ef0a1219ccb8096931e45508649088690aea201496f971110b6232446294bf1d6221ec392893b2b9619aca10586d8d765ad643087f32d695a5e2849696b0d720349b45869a2fa277c8bd586792420414a9c5865924202bc4908219011e0d34a305863a3b626ac8c0586197463db2c2fc6352b8e59d2c2ecf0b2295616e4058850af0b106cbc25859906226cc4165807aaa2601ac2bd0691f856156a718ed0a5c74b8c49258538cd647bac28c4e723d5613e3fc8555105d61360c08f1aacf324bc2f788ed2cf159265509648b09736b46d58daf2719611e63796c2adf35be483a5225a8864894c235849a24e30e2c23d1352cb1611634e96a2abbb5774428552baa564642c21c8051fb9607ec0f892ab0831ebc8a3583f924a155c9a98ea5a2463a948f7583d84de549a8a0d1411f1d60ee49486b90dee4732739c92b189a449cad04fdd924a23b42ab8fdd282e4d4c752ce811d495a0e9b894232ed5432649586711242142425590c92d0639ca7b7c671041e4602aacc4ab219255627c2cf850ba244529f3c20727cd3a964178ea51d323b4a9a6d34d29d55a6e218969a9fcf3f9c7b758398d862152c1bc693252560d628497bcb067021482150279efe409ac18cf8b25bd60be491813306fe38148d257a7af4e5e8476953df866e4f7ac16c8eb25a21ed4407880d29a5607e7c4981eb05736fc6e09024afbf248433b892b0d72248428487db29de12acbef582988722344b53580d924a19c42ec980cb0470accc11516f89c245bac13c4ab2111609678b86ab2b4d608e1a69470a08f14248234e739256248433b87db1ce554960579524b043554c62d51fd806e47f2a37c7c328dd484e0d79212b03f12847b955f9842257e2c06c9250a96189cc06581da12643ea9a4d303269140664d490189cdf059473752e7a5d24b9c7674ea39d463b4abfcc8cd2ff1606e21382a51fd151c62229470ae9f249422281ad2e9d606621d90aeb02f4c0c76784a90ce23c42bfac92101565fd2c0ad0251249604e2ec933b0c19604646692deaba7400c98697e3124a155cae94f53887223348ba56ab91d65aaa7b2cf651ea55a0e490968329d5399e7338ed2b01f0814945580da03226a474954e1a9c25caaacbcac92b2e2b1ac05c5c90b9624eac04cf552455601e62d980598de5b1a7fcc2ab1ff1600e213807d03853d167a283d8a8df51bcae686bf0d5243d2b9fd5e521f56006492980120fe5cfc76858019c5e5ffe12782f2affb0a9477a82f6afe33fecbf857fbad523b32bfcc7f525bd5fde3e995d0afeb022c82157f38876513abbfcb7116f23da4bbf57f1a5a6534abf7cc9f195d5fb61a6808f2a155fae19b91baafd32d2c0cc8b4cafcf43f4bb496c9224e313c93d52498a1a5f6aa21cb71244e5964b5094429ebb1f0cb1489a723b13d6610780e0aed75dac5a55261a0d23c5c9304ef19b4a369c77855778d7e394cabb54b79c9a3944a5b562190121784b10523fa47e3d6278acf151eb1) (ReplayFast.packedGroup 6 0x1ae438d96db0f860f5476c975f0d26626ab6dd73f23663c1499858ddb0325d84c7789210846638402898dd06be61bc1ea96fb22120874983945f1c7a63b4a5f898f049e5b6c1475819b1de0d4c490576192525a4cc77892108466384c6e835f30de1f0cbb0981908ba508435c94bf2a4e62e477e80852eca517ca678f311e063b6439a87390e065a2c7a657658d721f0c1ea835f10d2248421180512eca4f8c8d98f05227e1c6c147824f1da204d41cf837aa8436064bb098ef1242108c028835f30de0f548c4942128be02b498391092df60214177973f2e4652547d2576586be549cc4f845708ba108c49080512e7e5c8cc41976529425bc4bc297e3077e1564a2797d1224562e6490805107aa5bec884930728be38f412782f91c560a3aa10c3d531de2484028976131da606422e9693084663741af986f1c7a5084b37837b2942380404298b92e7d50861cf9818aecb549cc4197231f4938f649096fb2a16085c08581071efe04d41bd837d1c7a4eb2c0cd7610f860f54b49835f10d26384c77892100a26374c37857526460ef436183c330325d94a109527276e1cdcad698a50a1a143c3808fc4a76f2484028988920065ab48d9844105de4ee4782828f053244faa10c3d531de24840289761231261bcc6e98e106be15d4b499323077a0f0cc0c86c30f86108cc4f952705de249420b90032eb61cdc8d994211e0a4edabb2c0ad2eca549cc4458199242108c1af96fb221208748a3945f2a16041ca278e3d06fa04d47bf98ed303252fe39697f6b1db63b4a5f5761b1de0d4c49058cd834a249271ec38d1c7e38f41c58f7f319a3b42b49d8ef12420d7cc37816b02d25cfaafdcf8b2b5d38e61b88e3f20e16386c7798e1313e573c49258138a82604ac70c2b308c60f54c70835f077a24a436187c3078641bc99198ef124202bc1a7857500a261bca92989f124a38e4afd8f05019e44fc78d969322120874bb098412842400a71cc35f307a0cdc2118921015e0d3c23180512e7e5d6c0978e38b1c363bc490835f30de05ac0b4973ea9531f4ca548e1f2b0163c609a81fb037963be28498ef260e19cc1af842312521f0cc78873b31c163c649287c331261cdcc705897901e4682c77c35f31de1424c4b95b98e6e56e2c77c575223a599c49257ab92420144bd58f1ab1db387c8c458dd8aea1fcc4318929242a6372c75cf170dfe4622c6ec69d0f86442c490805107aa0d4cc4f983b124a55dcb4e94d331b946ce05691b2ab7356e44944f9580ee3e52c74c04f1d99639e7f0917ab07b0ac4c1e57f98e6e5fe2c72d0232495638e849930cab9721e4ae558d38ce6634ab6ec8f12db9638623186c32401637e83f82972b7963763389306b13701441a9989ab1b705849598186b1b3561476658d78e5a4ab28c7c661231d635643e9548b1a717b498351cba88e472a758c44306b64412869c6d721a61eeac5dc20f31756226bad97ce9c2f3c5c3559580b1871a4ca32553d8aaa54f2c37d86f125e630c36b827312521cdc3e194092402143c286989f124a17bc7ef58c79242014410c96452df602248b258c3b0de630c40598c722c6627c4924f9f925e17947cf58c7b0de24bcc6387372b7224a2c63d8c306de0db41b1834b318e249470b986f125e0f54907931d22b261cc02793e3311241fc39b98d120e259c42848677260d632e06a98caa61f24a43e1887122164b9ac63d8c3101661bc8b158c3b186631cc4f58d1925e179446898689bbf41fc6ef8ed0b18f61bc49798c70e6e56e449458c7b186627cc37892f318e24a4c68892930de24bcc6385f7285a3b5439e9583318659142fc834b07aa483c7668e112aca58dc98758d1b17a630cc37892f318e59141a583d5241e17e42fb963731a23c5c70893731d6163468c49069009e3b3476d9583261d3ac67668ed51fc1631e2ba986f318e618c32c943b0a1224a44348eb0b19f23ac85f4eb1925e61a446488051d6242fab22c1a12c893ac649487c32e021b0c3e891cd10b63ac480358cd80ee47dac65c0d30379632676690a72c89631ec378737125d4bbe977853b104a206ac62c92f100a458ac61d86f125e24944029162a70344249c05531925e17bca9858c1a0fe0454ade518f8f92463ac5fc5090fae417caaa58bda88e61ac7f058bbab225262c5cd3e31da152ee49787312975463e464918ea21724a4362910aaa5354a449758b7927256f410181c2b16b38040de58b383f241c2adbd1092b6d6286bd59176ae130344a295503a92a4592bacd7591da162c682f8f032c76147497c4ec78a1a3b1a956c7d70a12457ac3fd3ad070161be1af986f30fe62441db9238b0ff61fc49092ad015e517cc4f892506a60144a1d83d512521f0cc588e11299e21a476c95030f6a41843389306a55b0d7cc3792ad31220edc91c52ad92521b0c1ea892930fe2484af2943b00a20d4cc3792ad08c61f0cc588e1130e621a478b91911e0a46cc7668ed92a065ddcb8498a0b0e705acc3958b19252462414786b90e364d3a956c35308460d7c02894f128760f5449487c30d8621a4c4d91911c223c14956534fa69e24a2977d1a125de04e41c058af8cb65262c56d109230162ae8849316b15307f40fc8ed0b14f0e248d758a58f861b0c3dd58a392420144868829927716286287850d29a63d34a9b91e2b13f2484028821930ed))) (q (q (ReplayFast.packedGroup 6 0x81ca6288c328725fe4c50892520fe3fecba456f18e6e51ba71ec13721294c3e35c9554a6471cdc991892eb0771114a2a500592522184802539d86864e727d6cfad1cc3277442950d992521ae486c512fa25e1c74730589b86d24372998c5db2dd962ce36187b700f244429bfcb7928622e4c9bf53b18ab2155c877504f9b6236ac0428f9905ed375e6eb8ddd2381545649587d30d9a1aac8f04de19bd237848e05373860a021408291f6a09b248c1e2813725660584bd652cb878a4b2a86fd06f10d2468a84bd0972e25488e7af923516825dc45bd922321be41329fecd1d21f24ff2b21c92f0e6e45eaa92c33b2a4962f60d7934aadb301fc03991d6ad0b248c0c6803726255c5649081052e295b36b668d129e6f24840448f36af5b5eb4491584d83066132c51c0711bd938e60248ecca9430914959588392422acc9e69444b1934564c64573f8c624a7a7d5cc371ce5465e4959197130e3eaac63d4c705ea24ac78b887d105963766cf8f71236b01d48da5457a8ae456c49158c59dfa14648bb519b9c0e37ec8cd52e3924a04fc8a1545d925e17bca2e58a191da5f8c492808f215d62262f79182a1a74c4c6fe9668a4df24bc3a190b0abcf24bc47595e6ad43559c18094caa4533e64a654e039bee380c8cd53e7a7ce248a9f4c923040e4fa2afed5fd12514e761e5939cabfb1aec83783c52bf9489e550892115664f34a21573d96e224945c2904b2e795dfe0d289252ce253fa826cf5f246a2d04bb8922b209a5dfc5b8922724525a8493b58b1ace24c1ac37d45f23f15d86bb0986f04e624a436b87c331624804c4f89250f6a196c93790d328be1764c448693269e15d4755989f124a176449080512016628477e85570ce24b8c8918ec3225d48e64689830b1635d84139892930de196c39a873925f662c4bb087390e6a4becc37865b0bb262249a058b1924a627c284916b311a392cc5858898a126224284892100a21434a2f92fb29a6628476c9238b1130d4c490512fa68e1c7c730586faec224a413986d730de5024497835f2ec209c413b892904e61b5cc379409125e44bc39d83b7311161bebb0827304ee1424490805130de202cc6297610a12248413b95e52125631649791630e6e24948698219201663148ac586faec209cc284892100a2143c286945f12521f0c13882770dae61bc1ea98dd0e6e434c8058f8b318e24942f797f922c65af4bad973f31063b6409794a129a651f41be83c3243a478c9a78e391e2e465cc51821d2d0962567119196a473022c8b258ddaec209cc284892100a2143ca2f89290f8609c413b86d730de0f54497975b31ba434c805842324725cfc1cd845d08ae3b6409794a129a66254a3e838520e25b6478b934f1c7e628c8cb58c5811a5beac6ecf4d1db25cfabb0d76131ba24bcc628921317a50640289876aec363744978925100a458ac5ed45f318a248402897670a1e1434c6e892f0e6e24942f78fdeb18b6374c628509125e1cdcbbb8928b1d33f8496e58c5b1ba24bcc62989f124a20148b1542d8d725f6ac62c92931ba63144059163124a24bca16834b241e456476a804f31d222ac7f098bd2ec2590ac74d8e90cee4c1aa16d8dd318a202c8b1892506c624bc85f920f22b23b54a1658c592526374c6289252c8a63a4497986f0aea60f41a5920f1d9a3b5402797112c863c5c9b98fe1223d5d8678b9576a2eb61ec6ef569b8786116c106969a9bdb04dc6f658e9a8be142449080512ece63744978925100a458aa16cfe11db617dca1685ef124a62f49b98f170696483cc749642b19f24bc7c598cea6471cec39b9892b03317dc80658ddb1ba606499185d9313e2492991d8192646627c49258ed92423c6cc768f7ea64724a4c6e85eb0bde4c8c21198192ce20f543e1906122ea1cec3dd87b528be534c349976108ba115c805842312420144a8a934f0dfa413c9d898a3026a62cabb0c35f29e145d6c6e96710bde108cc0c892106a60d7c8ba845d1f4a41841ea976110d21f0c2f685eb26460144c37933112420d4c3e1805130de0f54a2f850f29a63d34349989b30764c3c12782ef1c794cc63db87b50e6a3d3497d8ed509264be4a84973f26621c0cb78812f209e04eca7193b0a647108cc0c892100a25d84c6e967106be0f5423180af069e4c8c1de83c312521f0c361916108c60d7c21198dd2ce217bca785161924a0864b22987b22c256eca3f90250e5a3b44084810b29521ef4287962323f649f42218938a7630a7c9d85819b032630c49458e18f86417c90058c38566142439d9776ac4717dc2fc88b52c4658dcc615819b1ba0d7cc0c865b0bc2178c98f84631252417cb1d8ed50ae66382c0cc9290a12108cc6e835f0f866064adc850931ba6064963900b07aa0d7c43487c3084659c42f7988b20c217ac2f68fa522ea5e1439a8f4d0882115c97d91cb09264be4a849565049e54ac998829f0532434449c93831da20e7cc4255b9924a56e4c49576182d205ac7ba9760b1c314249a089250a121f0c1af9819310e56e645b94d6aec305a40b5835f30de5d84c6e98190772108cc6e967106be56e48ba5761ae7e2482963c7c306be1ee439b92c6b033108cb38835f08c645d42f7966712495a4e76c8f74ab87570c1bd58dd925263741ea969306be21a4c0c97610e766384c77892100a261bc1769189051e) (ReplayFast.packedGroup 6 0x4424b7d919d008e37a476858bda38e24acb7883eb124e265c2848921317a5614c168ecd21ea249c2848921238e24acc5e95852de260b476694951db2534c286850f0bca622cc07840107ea118c34c9537296e1eecbab8f170ee257b2c07d6f108020fac4968f29299543d61e29608b05b249c284892128be1004201808b242d62f649384630a1224848e3892b07d6100c4cb86d707361eec49498bd305a249c8e3892b04ee142449096f1258d60b6c16850d0a1e179476c94d32c1243d43b8988ab05b4594778982d1259622e46792a1118562f68e3892b04ee249c28489212de24b1c8e3892b124e1b5cbab82770a122484286945f0a1e5bc420083f5298e0bc47948281125a60cc4689831292a2494c5e9164a58f021404592c6a38f249c2318997238e1b5c1cd988b125a24a4a04892d2fe25a8a9bbd377124160ce49081053065622e49491c7076a0e6c36b8463124e1794b78840107d60fd4201845708ba265cc458dbb1b8236fcc0791c71b7e37046dd8ed5076a1b5c23189270bca10041f583f50806115c22e89970e6e1d2c3a696a1299650dc981830312423dacbd78f7f041e62b477c580fb01e5024c3589270a1a1794baf93032fe25592c07d4cb124e3d3c4908ed50bca0c0418182ff301e51bc7b193c71efe064c099817e9ec73be488492911ec64b64c174f639f323d8c8d48e3525b25e92c45c40107d6118cc4587370e96532ca1b8f2912415f7e039942ea8df248449397491efe3dac286946eae93249c2f2928b1df2083c8849748b11710041f583f50806249c2318f4f31162484794978529963b343e194952eae413abfbd5cf1249471e23183eb132e24a435c91c72fee24b4c3589270d7224b4a04850d0bca5d7c98196b92acb0f141bd81391f055fde23186b9124e471c7a789212de210041f583f50806265cbfb8e531ca25594c3581670d723d3c49080ad2d52532cb5c97deaacb622cbc28f291d9a532ca4a9875209d5fde23186b9124e471c7a789210bca5bc420083eb07ea100cbc293012f72532cae497f728125d7cbab945f1db215e417b94711d9a249401a93bf1ede03a4945588b88020fac23194bf0fa651248f28de331153ca62019785060a4b1ac07c0ad006a24e4a27980eafbf5e941e2837b1c023e62bdcd6f108065e1498089270bca0fac1fa845708ba265c1828303292a533c7668ed5006a5aa47cc8f6b0a1a45a4a37820f07825ee27b5c9270bca4c0c7b551c788c6249c2f296f108020fac1fa840308ae11744cb87370e961d3449694cb286e4c0c182830312425254bc294cf26023b3476a80352d523e647b5cf6b29064a448c0820f251637f41e0944e9ed715646fd8f6b2f49386649397c7228e24948849483011e37e48ce527d8f865fdcbab94a8af0b022c778588b80e64b1ea4a8eccae9358648c0850d26055bc64cb846308060fd41f584012de25d24963988b125a5e1493e86d71c3224a476d89270bca50dc49091c7111a249c2ac85570aa6153449294d32fbe023c79494832c1a4a3c8059564a38f38c48e3900b0fa60bc28e3c88d1db6419498191c71f16588a93ec99708c6100c1fa83eb08025bc4ba492c73116249c2f28edb23aa3c5c93e874d2bb6223449093e50ab2154ca419472a38f143c8aa8e5f0f6e1b7c8e356238bca3b6c7b59623269150de3ed94372bb555967da915ea3971f3c3db527d924e49f48f2807d125949f694e8f310a1e49f2bc2cda91b46369c87d588b9b52368c6d390fb125551b62f28ecf1f1651b43039160a4fb179476d94d30a1a203c93e52c7ade209044964f6b8bca3b3c950853d2691630e33a8f92abb7576c4935749ade224b403e9748ab73154c82f5749ade224b476d840107d60fd4201892708c6265cba495b9048224b2adcd1e51bc2470494e95b91252630c459874d115a22dc7b5929d12520c0449398c30e9a1ae476d8f17040e514c768803729021edc3ed8921260622348a39205104d56e66d48da31b4e43ec49552058ab2520aaedd30324295c3e90191111fad630e94e8f312c261424c6189209ed71d0c4939303242a24847b5900b0f420bc48a3808f2e1d3dae35c87b728be630e10394532f5d529e3368679222951be49385e522d252341078dfcade35bc470884630e6e3b6c200892728de529c28494d31242630c4688f6b08025bc4708946f07ea249c2318edb12521f0c39b95cd294e1424490920328760b1cc6196070a1a534c28786b92eae0bc477e808f2bb53dae495983b124a203c96f55db924a249c2bc86712bb617f48c058c3ade21004708946f07ea249c231840307d63b6c49487c30e6e5734a53850912421434a69850f2876081cc6186b92eae0bc477e808f124a154433891231152227c9a494c51ed5630e49094b51255529ead68928a92f08040e2546f9252118c49396f11c263844a1d83eb0806265c120823f0e6e629439b946f078a4ab449094bf12561f0c805949711d61f0c39b94a7305a581c40787a53185525e6f6964b310a01fc03b940d219a3b4445187690f0a011ca4b92052311630e267900ca4fb3fec8b0962382724252a54c921124a023c10c92e328c145862a99348ade35bc449458a1840e41fc6ef813120e15bc61f58e3d119a118c39b8edb0802100c49387c32b9a1a74b78989b12565a3c35c975f1e622484bab880328be)) (q (ReplayFast.packedGroup 6 0xfac1fa8403124e52546f5856923b6196ca8b867121dd470ec16892307ea100c493945f0a121434a69892125f646842ac96f10cb64b448c086112212249404790eeade346842ac8ed91242383481a982d12460fac1fa8403124e115c22e8463132e579476696f1041e06d48e19180ade301f4490945312525bc4122951aade301f40e1945312425bc403e89212dda249484e8f0d02160424c5b93ad070e0e0c466869d10e24bbc4614f0d81c236dc812900b2f655bc67bf80e1006641fcb768924aa370b24a8d4e0d9c1a60b449196f1124e118c7868edb124e143c28694d31db63f848b04f0da60e17e4c0c89289c1b09046d48da31b4e265c7068463206a5bc47868463124e100c1fa90352de255a48848edb0a12534c32286471242468446185590c22249404790ee9e1b3cc43e189289c1b43ec49555699db6229c3ab8f310a122484798850f0a1a4d242ac9482a40b249cb7694770ce2537ab78c463124e60b449185692de23ee449082411db640d420083eb07ea100cc0a918123b6143c28692052691605603e91e5253a573449456f1b05a248c120840107d6100c493820f0cb601f4a2991e52382249cc1689230ad2118c94e8edb12525bc490a8921206a1004c4d83011f3224ac7bf86b91e62584c070975729a6370cb769814a06b60b4491840107d60fd420189270e6e22cc3a5874d116e24b4aed8921206a196c03e9499027255a432d892d00fa526409c97850c82520c2ac8deb26923b547668241313624aca668928aad34c1c947916128c540d681a88b70e961d34aed8921124e60b449192fb0e6e24b445983eb07ea100c8c091db2906518c2ac8fa1234204e4ab4503588061d0c39b892d124e60b449188b70e961d3497d95db12425e14459840107d60fd422e8997041e46048ed8f5b2dea4424a419463124a156476c808f234240d48ce81391bf238340f581ed2d423b447bf94611e1a0d2401f93ad1b833b34120837aa537090406897f0ad431cdc49682452d415fc649094cf2fe13c368c08f5b22123be2bf8cecd00923be2c16c40307d660b409b97f12f7224b2b78c8b72b995fc6c1683eb080637b4c1697f12c96265c1e296a31c525bc41f58403310a01dc768807126025bc46d594951e1a60b44cb97f1078a5a8c16584632c9638a4a1d81372de20fac201845d25361cdc49386d704ee37046df892b12524e1c7a787c32812092cbab937520e2439c1038ebb1e3660ac7059208a53700cc09b83c5124e081c9f3817f1b8e15a494d4f0d80e23b3294dc73723664a6c490940d114e4852bf8d7f1125161e6c3c94cb1c5638847864e0f852256f28decdd5232d5eee03e94a331b15fc6c1683eb08065fc4201982d040e4e92bf8d08b00fe37b29e9c301049e4f4ac5ed5e531b147f68fe8ed0af73081cab4582db05a24ac23197b9125a1cdcc5e8f310f8624a2c5ec9270a122484bdc892d11a2143c39b850d306224947c598bd287660b44958e191db2394ca2f85e52de210041f589972fe215e4804916102720f141c097bb027246f44908925011e249c2f2840107ea100c22b845d02ce00d4bd691671c1e381471b820f230244248ce94611c7e5322bddcecd242601fc9498928a9930d2449c57b9a37a60b449598bd2876249c2f296f108020fac1fa840308ae11744cb888d2f722484718978526020f1412289290d725324287945f0a1a38647c58e531db215e480491612f763b3409c8381006a5eb47078e051c6e3bd4bfe8f7f25e2402cba4906923c15326c16892b317a24a435c8245078a5bc420191bd2f0a4c0449385e522d25234963820f1b4200d4a64810521a53866287850d2ced5ee649385e50afe4852964d2c90b0e16247da52c7a58e10041f583f50806118cbc28f291d9a0bdca4a900b00f21edc781929d237d59de7c58ecf1f6a4872a36ce1d2405471e03c942ea37b24a48de8463305a24ac49394b30fa61d0cc5e85e50d7241948e38e530af251b48c051c7a87652228dec463305a24ac49394b30fa662f4a1d89291fae1ae43e287c120ca522440789b90bca19b433c892b0d7246f4ad99116a37b24ac35c87d30e86230c4718fcd0ef63faac16c9270bca60b48de892d08c6471c3a189270bca5bc420083eb0806265c1a99785260263646d094951e52041403c93732cee46fc494929d255a23ac87596a503961b0ca9c945f0f6960b6490857f242952263a19488a37b471c49387432a5d471e8e391bd0f8624a28dec927238e1cdc468840307ea62f4a1d91bd080260b4bdc94b51c623874a638e190a1e1434c1889252de24104b03831300fe525490998d89c33249c2f2857f06a6451cbe38e18af73249c2f2857f242960b649385e5124215fc90a51bda38e249c231840107ea62f416394c71dfa3c7439b85e51c622484af898e11251471eb78840107ea100c49691c706a65e1482791bca38f249c2f289210afe48528ded49531b1540e04680872a0563668b298d8b1b704fcc6d52cb82c24b2ac5ed8bd237a572449651bdb17a4a7420083eb2b9246f41829495317a4a748e3892b124e1794b78840107d6479403991651d9a5614490857f242962f68e3892b08020fac1fa8403317a1cdc3a1874b125a60b44908353209e5254a65978522ca5ee2c16d8bd0e96249c2f2874d2bb562f623198bd0f6a1b0c4944e199c32) (q (ReplayFast.packedGroup 6 0x248c20083f5124e118c93e9495020a3f4c287945f0a12143485d812f124e1794a4a8169206a100c4cb921f238a24942ac8df31f1660c4c5792d10c0247bc8f691091dfa5464a85892b20163ca285dced920be525403c903508020fac20190ba9fa7249c8af94192016413c7e987d31256014404296faa4fb01f420083eb07ea100c93e9027125645948418927305a248c1f584030bde19c484d9477260e04e4754850d1de5420e492908328da118c4938fd3204e24acc4f8924a8db5154a6d8251060a61cca67946ca17704bc85d90b92a164444bab5083924a0864841502788c640d449386b91e9e409c45a8463305a248c81a892707ea100cae0867128ee4c1c2868f8aa04f118cc168923206a249c35c8f4f08020fac1fa8403315e04e484d89250432450c971808f030a5bec805975722be5624a2f9026ab8324948a18219011e0614b7d880d101e402cae0527d88c660b44919035124e10041f583f508065d847048eed1256517c28487a524fa426c09c91c30a1a143c7c54eedaec257444954fcb995a50fac3fd6631e9d62be75493dd12423ee6c16892307d6100c49385691f7201f4c5753dd80fa4f72704d7610f863822720ce41020e042ca72987ea7bb24a47549035305a248c20083eb0806249c23185692922426c492921303d64f744388fcb1252248c43889270ad2179432d8eed252252344678f39295a3d6c8ca86790a1a16acace86bf0d2a206c75b8ff1036e1f049528eab0f753f2ea4c81e91f7246547e5849329623f848ed91810a1a16acace53dda92224a47549035305a248c20083eb07ea100c493846327ba249c6f491111f2e394c7288e4d0d7e5d5c82794892dfa50ec6f04f979f2e143c36287b4a7bb4f74778921329394f76231840307d61004c168923206a3aa449493dd124e3b6c1208f970a1e502c36294aea7bb52444cb94951d9a4f7476a8e071f2e0df41c08e531ca21afca1d839b072a478cb3b90aaa7bb5254a488927305a248c2b489291d5240d420083eb07ea100c2318997299e3b3476a8f9727ba22bc476892526fa1afc0e581d32a065624122975706f642bc1cd83952dfa3d629bed483252252648c053dda92a3b34a67903508020fac1fa89970d7e4f7435f8daf2b120914bab837d29ca5c849be94bca7bb3b447bf803301be4f74b8754b1a92a24a481a982d124610041f584631db61afc34a94b1213a3b3478b8ed12b125d5c3dd934f0dea5654495804b232d42766d79495206a3b6c35f94cf1d9a42740198f352a95426eae794992de942ae78b90aaa95f53048f24f97924e15a47f08f9729a66234a4c91da9eb33f5cc3c55039da23dfc01f80332a06040aa48d82d12463aa41f583f50806070470695cf011e2492b87cf352139540e79a80de9b6f07a49024f398bca3ce2902d213237e47947668e271da200ccaa54dff843256ea794c079206a10041f59449060a46fa706c9270cb61794b7a9291221246729e9c6ab125551b6bc28ecd2d523e64768946d299537666ec820f1bc93aa6493982d124615a475493d32386383420083eb07ea3ca46ff807d124e0c140429373209e07ac8e082fd124a24a4a1d8f170bde521c9024dffa92a533c20183f507d660b4491807d1bfe3ca4bc2840108c636dc84e83012a06470407a89291c3a3894b8791969b6f3ca4201978500fa60b4491840107d60fd4a2d94951d9a36dca488e31124d5246a8194909b6f3c6c8ab8db7011e24947ac96f4a13b3dfcc168923292a3b447668033007e0384812820f213937fe49385691bea37fca57820f0cb6070aa81c3012382387417e4f2980fa40d420083eb20160d4c495944923ca46fc7138f29015a40d4805892706a624aca24895b00fa60b4491856907ea100ca8180ef01ba426c06f81b5006652bc6fa8f98aa0702b403e94911df236dc06f5491820e3dfc8408dff2b9e5bd410798029d5340d449384630a1224a48af87db25594f4e81a892708c624849e98ea91e9e1b3cc168923124e24842848fe10cee4c1a9e9c92112524ab623183f5080224ac4938509206a457c95693d3201660b44919057124a0fac201845708ba15a4a4693ed1f7248547f0820f00fa535cc0186bf253a44440f3907f20aa3bd4a4891e3079a3c5cb069503211d470e7069035124e118c8e185f90bee545cb7889270bca01f472692c7125617bc49285f70bf240d420083eb07ea100c2318f0d015a09dc02589290f86417cc7098750d2655dc3dd902531d6546c1d380cd23655bc649098e11251545e49391c30bee40d42318fe129a6502c4944f0d924e17bc492840107ea100c9a58ecd292a37ac0f59198a58f249c2fb85f9206a118cb318f4f12424b1c72686a72aee24a2963cfe129a63b54a5992c6a387470c7268f0d0d4e55dc4944f0d925260b449189270ad2118c90a8e4d1ca2394c81a840107ea55dc78b87c320be1eec490892b0eea52d28e1d82d1246470c98389271e1a60b449191c3260e249c8b4820f0cee383420084032a2e533cb78807329b95bc6706982d1246249ca678ecd0ad23b54c16892323864c1c884903508020fac1fa8403124e118cc4696f100fa3b3ca29892928125d7c8af86d71256402c02598c51e3645c47bf87592b3223ac4614f0d8cee248284ed6f51249546ea29892b28fe5224ba05517b05a248c8e193072212) (ReplayFast.packedGroup 6 0x4864968892c9bb337644954ef1a09209ec13c90a69bb33f348358f8ea0934124494587fa0d212a47f0970aa093249c198832b209261fc98657db8e5a5f6ac3fc57f2d214126405965a9b93462c6e49188a1f72484047957cb0e360ec49052b5a56a248abaec43923c96226c44892eb11b249c2ba988c9bbf377c49656dfadbe5d72c0cd75b214e6062c73d8e7125d61a6c34892ea3cf24bcbad93289bbf109c0d2892d00fa47948df94531c4e377ac3ac887293561e621a82411c79427668c8d4f2dc93bbe33c8eee9bcf0d7c9934e65a12255fc8d74e8d9d1a3992b3dc137086a5644b3d50b39242128c28290b2a89b058449153b5a86a4ed2ac0c92b04e656026f1c37502660dcca658de328995396496813700fa10d47e3943529ca3fdab76c5512dda163c2dd558187aa5602a72d4e50379477e22d91dea55b24b419d8073255a50bc8df8de7284d4ab6496833b00e64792b57c92b10fa5aba951c24106f960d639698349b6f14243ed8f02af9321f4a7697c8aefb45ac4df9146aadb248c103813727ce25c48d34e619cc221529eec07b23670c148df509bace217bc2f2909f124953ee805834b22bd54c649787432a62276ca0d5643919a590ac0ac07324256066a2e8924a6db15d49b651999b52368c7ba844505e142e6805834d0f6d3c3643090b6a92b5dc48ad957aa06b1604493575d9672248c592915b2eb940c6404887f20613ee634a9464ac7b2234b1e527d9e2e1aac17a4f8d925e177c4768f8cb05b2484085834922ad625e2b79896b15f118cc57892d305a248c93e8927124214242b492150bee17e48068928b15f249c93e89210a1260b449198af124e49f433b8920b15f4c1c45a98af02723ee293ec3eb0806249c93e85e50bde249481a8da11b52525478690b8a06b249c93e85f9206a10041f584632332517ca678edb125260644968241302942e685c9364a3334664a7d909b12560e9c201892724fa179420085ef124a4d2c8b285f70bf222d481a83eb07ea143ca698edb1d9a012c8d9892920be4f74abb96fd2ad94f76496807d27ba04e4784977d03d603546db54fb9252100c1fa83eb124e60b4491856924fa17942f7892529f617e445a909b125640d4200846330320d4ca6b892d25465624956947f1be9466684d892b0806249c93e84010bde24949a591650bee17e445a903507d64664287850929a63b6c766804b213a24ac76d8ecd00964594c3c9875125142764948403124e49f42f284010bde24949a585f70bf222d484d903507d661d4496807d27ba3c240f5909ca333426c4958403124e49f42f284010bde24949a591650bee17e4c1689230ad20fac1fa846329f64664493927d0bde24942fc88b5213624ac231892930320d4c49692ad28fd46666fa9879201a24a2ab6cf1728a961d6c3a956d2aed62064928df51b62377abbdc87f100a527a93ed09b1256249cc1689230ad210041f583f5080649f47769181041e5dec6d58db11b6604140428de500ee62046ef91f7124a59d447790eaaef7249cc1689230ad249f48c0820f1dda5decaf29215213624ac20083eb07ea100c4cb94952332544c8f38dad22ea61c28f3c92b06a63b447bf80471c62410a8ccc20f2bca0d4c8cc8353011e51fc17e824f22e94666c38919904a2093c7668f7f1c62479a8ccc3531c620bf2c38d41703f661c26fac92520fe3b448388df52331544e495916506a6093c7138e2b2a2643ea93ec927305a248c2b495e5213624ac1a9921508020fd42018997221219c4492808f2e1a4674023804b03d607a47689495049e43ec71382fca137249cc1689230ad240d420083eb0806118c84d8f31291a4a7493e892d209249f4496982d1246426ca46903508c63cc4493856908020fac1fa8403116a17e42fb85ef315e01f4c3f8925125204e4ac49111011e53340e08dd91de242747675049a60e48548b491090ce2083c03e8925300644848df91e51c4e24a483f915f1b86402cb86509d83d2427483f527da136118c81a8f310f8624a284dc927213640d4c1689230ad249f47c194d330d624a27c1c5f71f0549f684d927d124e118cc168923206a10041f583f508061424a2f850f12521f0c35c94bf30d65d5ca698fe11c6214e4784904930f607ec6fc9483282d4126a309377221241a4824509b924e118c287850d1f161424a2f9035305a248c20083eb07ea100c22b845d132e24b4c57807d125204e484d892525121ae409c929d06823cd47de9471058a38c4181960d1e2e37741bd83bf2e3a4eb2944d289292a100c1f5982d1246249c287850d1f1624b403e98af0272426c492840123ca50ec1208e19240a14e4c3d571da89e5c726eec53b25cd4a26496892728be60b4491856908020fac1fa8403020a01e494491bf041e37a46ee96f5233a38347849491221222d48c04eed924e17949485223a4465caa704cef310d23f5293ed035305a248c20083eb07ea100c493846308ba265c93e892d2ec224ac4948e091dda5a3ca5f945f201652a42f7900b0a1a517c28789292ec224acbfc98311f1661ac46894d325f656bc09c8f091c821554494986b25f63bf404795fa9c835e14a8581091c8157ee2f789290f8660c47c5953d11da57ec9ab8fb7118a23248f68f090cd641ac31c886d21b15e1680587d305ed49f6494927d08065e1293ed035305a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f40e198032c054b663fa95e69ec7412497f52219db23e8491091a11d9a248c09c9094a8df233c3fa91f2a4031cec1599200a9ab01fca6a5565900a596ab18c92f08c658c2c56c6b9208d5ebe8eb8928a1a70854beb545981b651648694f6b925e118c9618f7aa86f20ac4ee8828a96f221c3668854af1b221cbc6580f97222e9a786c6c31e195e0e4958c4d224e5e0ab03cddb1bd20bdaba4c66b0ca956a6ab382a52b5138261508e08a99310e4b4c91e4a41321f43668858ad6b1b0cb5a51f3afc611148c3501ba03647cc496873b2ba151b624f946ca7a31b149e8533b9da64cec26f86229c17045c06b4eab9d9e417c755582b8d9a4bd2873c92f0bee579a9c3c92f0bf249baab4c7b713aa1ed2977c80b2bcd53ce2c394f29bef37dc0bf574386965d0ac5bc57f10fe21429f8c80d0d4e4fc2accc439084661a2bdfd7bf125d42ae43490aaa2e3044403c80d6a9bb0904c1e4fd39f163f4a7e8c6b91fa157fe11f95feaa3724bc4029534b1d7538c9da5475884651d2733c6cd1b6d44ae094912a9d233a4473352c79dfa023cb78c9210cee14249a656f7969a2d2c5cc8b9b2dee18ec8965517b152545cc5481f52b81545eae081f71da1423e21097212f223f1c0998ed0af230914bc85573925a39c621093daa36724b403c91b2a11342248b68e711da546eea658349068246ec8df8e252ae5591e49281412c8d4ff6685925b27f9550e39b9542aa97249cb38857f242956564938509260d5c3e6d991c6a97b02bca2f87b2a56b04bc6d4975b0846538ab0ed61d239a41bc95a4f2b8cee44243388f2b124936e63388db89eb33d34baf5503aeb60da4801537da3de3a048915689925e1fd4b445863b0c62482b59c439086a108c496873730d14be6724905f25f1435e40396fca1571b0c85556699c0a59a298bc4df0f0a1df2972c92b25ca4c5c86b96b2a15715d473054af900e1b4c42c4de19242139c3eb86730a1245ca7cbc80510fe215abf0d7e1289d476e18082f4a9631f4cbd9c72d2f653aaea5c8fb89d6f3e2caf356e18586471ab2ed4532cb942b644390ad2dc1567619d91c6a32b3bcc4974f5b808a3be28e1c27b2a3d57061e783d3127151b638c8f8e9d533b348ac96a4a10724942aa95af0c0247ba813c189026605fa84ac24121293ca6b678e2926dd546649487c32a55407e366901e9be721fc8a956ab90fa5aaa90fc0af280d5046a088928a177201443e8850a1df24b415093dcaea35d448775713ace25c4a7e9c8eb2a6a27048c1563da05632aaa59c2a127915046a088926ae27101c8c1552588c609cca9257dba2125df2a08c6cf0e86143ca0897db0b125c4c490892d253a01f4a5980af28264552b89c6ab1c9a392472597130dbe58f27dbd6710bca4e9297cc57325f1536618394d8af8302f406191e4b19b6334be05845a87661129abd761124554961559524abf712ac4468f9c9c83389c7178378a61f1f6c98751c79efe471c7684f4f924e3d3caf8d5f11f6943161a590c4ae7f111496e92239f6a24ba9d2c2072749558e21d9562b0e35c547685597924604cc0c497acace73c5c4069576adbf3d7cb6f5415a82a59cc49157cfaf9e24ba72cce5b1cb24f34acb8920a6e3412c9b88924a227108c889892eb1c3394c728957726d2638478b987112554c6676784a3263140fe81f892aaf6f62bc8424f079e0e2d2c92b8f61164e2c944ba8b4ca2c3392c8b05887b10e24ba7b7cf6f124d3d1643f8f44a4931ccc9244f799ef25edaa20d44124455f16be2892eb03f395cc0f55f7abee24bac08c73730215ef639697bcad5f3924b5753dda7ba24b2764cec92e7d625e2fb98969bff37fc49058dd835663727dcc7f71f71634ec698926a85b1cb4a165893b12624ba883d107124157e61a195f89ff33fe4497518591164612becd7d9124d5bf639796fcaa5f1cc4a97567facfe24b280dc92f203647caa73d4e712495df6bbe8926a95323044975815855e60527c1c5791f054dce03c9372a73b08449ce52cba596248a80cc925203247bac4dc2b73135631688498c4a31f21cc8c7564586c659129a0d341124d3cce13a8f32b0bf18e4c2f5863b0c6249ac35c73d30d54d2e0d1934aab0b09dcac255779c9a55daa9ad535125d52466d78dab28ad48166da8db128ad5c96b928920ae3b3d34b8b54e59e0a0362944c20f272961fe43e96e0b0db21f4c3658e99f6a63a284bc92d0602557470e82f89bbb5f8c22295329c133e64b284ef19dea5dd47aecf5d12594ed61c093b523454b1688b917cab6b56d44935049a09224a436b89270afe09cc495888704f60cc4195827907624b14778850f0a1a3bcc42d87a90f5e49d4a698ed9241e4a9a778c9271de21b5c8248273125609ec198832b04f20ec49628e5112523934704892310225ae41d0831d026e3772778d04904f60cc4195827907624b14402904904e624ac493892904f60cc4195827907624b142bf88870dae216c77889270afe24ac443921529de17e42fb86e1212d3bc6490808f209224a436b89270afe09cc495888710b62194a4f95b31de209ec198832b04f20ec496296b907420eec192833330fe249c94485f90bee4c6478293e6a513248c49391472f9a19e43368dd911c24a24a729667217d37763a58e4d1ca2394cc3586a72cee24b49f8905512ae0dea944c8e11f22) (ReplayFast.packedGroup 6 0x6386c57892531c224b439b88c308720d7c7f45881900a596c494551386a6249422281eb25e660cc838804b1bd63dd2c00c353124a023c2228ed13002093ca30837d05e604e40978f832a2624a4c358eceab6f24946d995bb2b6e6202c70c925011e11141a990af28fe4a7cc0a904f31c2101c1b583ed31b238346fa58e1b15e606abb3c92100a25d9aa55c08f2e8224b43e186932ce64104179976d295551861278e2705e5383649189211dda383488494831bf251827cbc04b12463cac776592fb25e143428796030a1224844768925325e517ca6988eb1f2e069404788ad113e277cbf189290d7e638420282a507de24b43e1986b0d2655dc3dd904112563c5c805976d28fe0bccc009013270a39b2c70d8af1f2e64bca6988ed124a069445689df11d65f8cc70908512593e5e287850d11da2494c9796672c0546661599864b25f3b647298e4f0a12248447588ed124a22bc4ef945f0b0e64bc49191991f2e517c476892511d61424490992f1246277c45797e3115a161c76c808f11ce2384c57835f325a62bc47689251242466476c92a722ca24a449593790dae23b449288eb1242466476c808f115a239c47097e32f4657448c7900b2f3a402c490808f2e4a36fc7e28553111a3fc4bcc579d9eea5e747665379b03624b2c96d92d26f20fbc20482b31eea4024c3d855323423c240f58dd32d0e154c4468ff30d9a407cbd193429ba724ac1a9804b3236410c1278dd2a6f323b449297e326f164b61af98af11da2494c0d892c9f2f5f24495929f1d9a45847cb804b0b2a3cac8c052d79c520deac8dc9211da23dfc01f9024ad0f627cb92968712554de60d29378a333023c0d782b9242d64be284992f2332248447588ed124a62bc15297e3210a646c495887d13be22b42c386cd10b622bc96b963511ce2384494990f10ca64b4805834d0f761f04ada9006a33324b4a2f97e311da23ac45685090b0e3b647298e4f124a248404788af13be0d7c1e2919928be23b428489251242023c0d782b9242d46668cc8925313e24ac77f82b31eea5a1cb924eff924a248410c808f1dfe062409f919b026607a48d84effb13e24ac4908219011e6194a30900b2ba224a28ccd1610aa621fc8cc88af1c9e277c72991610272154c4768925124262bc76c808f115a5f8c1f782b708123dd498098d91dfe24ac1bd8381203e38a42cd8dbb2f5a5aa41de93bf1c6e38149058ed11efe4424a41953906ae3d128ccd72712561b348cc885b221246047928ec11d3a3acc80396672f45466609c83c506be2494490808f0d9a216c40c859b2332059c9f451999d9a4664805834d2ba224a28ccd19928c238448cd837eb25f277cb2d8928b25b2484047960d1e2e56d4c95c92b1f9a41ac8e45727ab0a5c9ab43d00b2d0d36ee9538ecd125236ec6df95d122ce56dc7e25929b15e6342c93c737240d5f2e49095832f95649634e8928b24714249875921a0de42828e2c12702760dac8e25229925a0a94914591fa0de473299ac13520fe500ab1ecc85125a4a04b1e57dfa63a5f7aba4c5d90cae5d2290cd8af243158de4949637266947c649782b308c647c2a4cd8af2126109c7f44fa19f4201f4a4c94fea9ef53dcc8ed567125d4056446892521c6505c476855726a63a0474a9015106549ee6d48da11b4a24bc8498f6aad935da4b64950524f5646eac29764ae675244aec9732b08721fcc21572786a65c9a9a6c9210a0613849a658539ca2392472789270afe534c6dc562591ea5892975c92b1f123e3c44684a125d53b264928ec930a63f328efc43304120ce48ef574b9b4e3694ba55919840e427a91cc7372471645e4978f9f13be54cac8ac43908423e34c89cf8b125d6446a2f9146b21f21d442e885ab21b24841a691569f4315447d0590b8c6a07bc4925909994a1e2c6535907878a63cac82d243186e5542b6ec8890cfa5b72a0fc19f283d624e2119892b2070a4c707590180fa63fe08398fd806e038a8e8ce112b4d61464779850a10f421c49450cd925a43348e8943b2d9d4ede2fc92aaab8b0414ae24e1f92565604139834f00a2387c80855f3abe61cdc9db9650b1f7249c7f095dab1f324ac1288271231163bec778926b1ef2ce48ad93e4b1eb5f8c1fa9182a16b42d44cb8fa49f7f3efcb3b58f386be6112874c8ed0bbe20147cd90e89f8b402c3ed96faa073468409c8fc72e4240e2b6fd6df24594ede180892cae831114ba057d1924a021cb03919cae830a94ba0572390165f8c1fb94a8ad1715fc43f885aaecb4a7c96158b98afe561a9b0cab312424f349b055d592561aac44695d4ac471fd479c52459e6a50ba921d243248a541462d557baaf6249c490967131dd5cbe02883d52311598e49584ab111a15e4b319302aaf73d7cabd972f124e4f345939622aa4f24b411e9382acc724ac3ed86a72cc64782b93cecd1eea5c9a94fc353011e09448cc522b9ebe48aa829d43b06f53b2638b87151d92414c94f542180a20d3cb7d56db8566569ac77c57f24294e0e6da8daf245224b2aebd5d72e555d4e78b86a72ea624aaa39ce1d1c4e0beaa12d42512554f965a09770a2df2484ac1916f1d9d588eb38857f242a2acc55094149c6b3d34ae851db9c3a476a8d4c80b10fe216ab97c1a5175e5cbac17c92d1dea532ab01d53720a262da7bdc4631ef5523ea478926b007)) (q (ReplayFast.packedGroup 6 0x10ec22095632b8239928c6c92302c2081c49486b90aaa4acc7688ee1026246344389920a31b563c8c68f890ce24df29a4ce310ce2223498193491e224d4c09c906920864dd47fd9181041e62ec0de985f21d547b618094d0a7031424a2f9375008a542c9c08ef8a3df07ec70391ef23da4a8c71c98c4a9330a94b9294989f434874a698ed9244224a44958fa100a20f54c7c98bd2ef6248a7d0d21d12566004286850f1f1617bcc978fa1034a61ea7d0d239125a143cc00921d29a615542868f8b0bde4d2409c93032bca109c7d089232b0a6454bdc521da44248e4496945f00fa5794213850d0a1e3e2c2848929054a60042f7992f1ca63b6c3a586bf25be4f3c90e892b20ce517cc979801247224a449685090a1a143c7c59221243a1afc3a5929d06761eecaa6945f325e600491c892d0a1214342878f8b24424874495926d07aa1d2c96f8427054a17bc1fc892b00a2517c2849767125a01f4286850f1f1638c4875950b0c064dd4068965d300661f4b3a5067a0ce41548d983012912478c78b983b23a624acc39805107aa465c8c49165312247147688f7f1b9e501a8e9ce310ce2155c87590e3296a4df430183f923a65eec277892324d215a49d58f81223641a479d916520863b747bf9675024e41c2936c929125a1afc3a5833b253a1eec7c5921d12564f3c96f8edb2bca109c2f786710aae553422283f921d6438c9be86031d7a1de48e997bb09da13bc936892324ca49a43f4856927565cd47c0888b1e7639ac939934f1d961a54aa0554d8e964b7c76d82a52f6e155c3388e31125617bc0d281a92eb6624487590e326fa62f4025954d0c063af43bc91d312464ddc74c84ed2dea07ec9318e9b0c7948763538557111a209a910d239125a01f4286850f1f1624a4152835312561ae4910874b243a3cd482a5221a47224a41a9892b125a64bcc0085ef0a1a143c7c5842700fa402c35c94d30aaa488270cc92330f24fa4766561da69e5872910c67126064d248c08139041e1824c5d81bd21d64df431a92ea9ff7223428798010a1a48e4496992f1ff60d7c2ab8f8b0bde4dd40829221078a573c4915221a4421a9c4135221a9a64c0c81c59158a1a143c7c59239125a60042f78557322a4884c9798010aae19c4849850d0a1e3e2c4949239125a517c76d874b0d7e3b349e78e1912563e5caba857f26a94886a69930324414636494918d227e50eca4551a18af246842fd91809c3314342878f8b0bde3b64a318e1925be622ca1d843921e948e649487c32ef648e2882c3d3220948e62868929247239dc9f99811300224a4c3589230bde64bc28787373062630c35c94d3119223142aa8137078a63cc1038ec92c394fce49181613002517c495835300a20f5428497f90a1a143c39b983131f2592c21c98bd06be0f14acb82072c1238a4bb14e7792466044c0085ef325e438c73b93f30bde155c338937d30d6223496893031d2a203c9a990151da64b6c421964aa7e724acbfc850f0e6e60c4b258f8b08720d7c09b83c52bca081cac293f31c5261ec76d975b260263aac3dc671260621fcc1f5239a4726002b43d2d7276955c69409570a47314342879238a5a32234c0b5811b022203440794d2b0231cdcc0898010bde64bc21c88c2b0230d7c0d28445315e6004c97945f082e0adc15982b90a12604496896870aae61ecc00945f315e06942228417056e0acc15c85092d0e155c338992f25a2143c28685ef111a24a4c3595d129a64c0c9a4900b1f3a3c2483481d12e1961ee43f892b06a651fc338987b1f9e3b4471690692a8a16ca716c92b049e0d4c047970d2086465c10a821b03a2042c7128e2d1c5659bc7d393ac9f9f60cca0290691f9e248ab43d68731916006c97945f124a2e14222980112566384c578f7916723c1c7a48f39125a320c284850d0a1e3d7c39b8aa126c23e2c91a988325a22d04b628b7116fe50c4b2681a520965794916923d1eda49dc91f95532486408cb2398e12cce2492b23d64707de0adc5d7973d18864394b638e730a1e17dc7f0947d1c3139ce46188cd19e661ec739850d0a1e3e2c39b9369125139cea698ed922c23b3478481eb196e24ac4948c37297e574473997e7192a402c93f8c9d252e5b2cc8d92511e864954a1f8daf2dc651ec67b974d2506496c68693a9250e3464880902f1eca452489c8d032509591ec57842306be105a754d3011d513ce6c7082a5124a11140d297b69ff714342878f8b1ff6518c79c4f6386763d8a7bcd8e1124a023cc97945f0a1214342878f8b1ef2591c818915d325e6384287850d1f163de48188925088a591c04792e304321424c00892b054a6054bf893751f3249f44469320a2bb24b439b95e51d9a45741a69686a0632494222850f315e369c76d8da3056e0da47f084170872230c39b949912593de60d28924b1c36004495880530556006284988130026384c40850d0a1e64bc4928f8b2cce24a47bc97b30eea40c2c00c92d054a249422281a52f6d3e5ec0a92192a7e06b496198d91f2d6386c40945f325e2494287850d1f160d4ca3f808f088a6384b3885e5114e22dc7f0980106a62494a3f844507de544c6fa8db5295624a2c00c2f1215e3c5c83f919f0ab221fc41358e186a62494a3f8f8b088a63842029567054a0fbc20482b9118624b446688d130f66004a028dcd2b6d) (ReplayFast.packedGroup 6 0x2494ac5850d2f75583e4928b852096583ab1dd0610bd658ea79dc927206a4a0479d89210f864a041af892702ce248c6de947324d248e4a6b915f2ece4c1a79dc9250ce264841dc962ca237108c1af892708c6599ca788925247256fa934c3b92c59405e2319016af7741447e056c7884645d2a00d4012d8d3abe8258eae9b9f2e34bfbd04b2c2d58f6491915b175e2c94b1e97f7244d5e3e490834d2e194a06494816712465dec49755719fda33ccab89281287e32c467b978ea38b402c1a695d0a313202caf35197a266325464c549da04a527482151d3924e1424b5b525380fa494a8ced1090ce24672a95c923078a565aa8ac87d2a29529680587db0fa65294857566b81c259ac782952aa83f2d2c5a697e9283e515aa80c4212d4d637e83498deae8b081c09b83c51d77058475d563d92424f345508ab3175e248c8ad8b25244e49e4ae78b84a5630bcc4c782f89fff3b3c78595aeaa0f3814a838ed0af6f0a941af97b71ffd39c6491892d078a565c738554daa9a24b27eccfd9127543f662190fcacef0f14b514fe591da3f9288cc92b223224ac40692e11251446649392391ca639344969119054a3944b3b943b256155c6ab8963cb16b322464595a1190a1f0c61c5611854e5842703ce07316948b691697452a025daac53c193314d5956495888d2ca95b0e49183c52869541eb348dc7208556c6ad889289e1f3c3ca835055b08e4154b6154899ebe63dc5934fbd96723ef28d9d8052d8e4156a828c56b00724841a7947ea36b023415391b4a73f07c41c6939ea3d3417cb778ecea2a319dc2b49150a183248c1e290c0a3d747ac2d891e8acbb3bcc97a55a3925e0694b16507d867641f27adc921020e3d6ab62d6712212451a7afcf5f2ee25b14ad1922aa8d71764a355767a21219dcb86526daf6a585cb95904b2075553619d92b0a0cf5dc49fb8f54b22b1f443e087bcb0f7445c8039186b17b10d4ac94e39925a0a849ed52a3903e20942dd585fa60e248ac6fc0510b653e163c1980b1f09383e707829b20fd383e70798deb02f605c8914ffba4565d128e6c69d0f8647329bac4631ec54d4e3e987450f6546dec8591b6a0772e0cba25123924a19c4891515fa0160d348af55bd927256f481d5921924e48e42f791469ccb24945c2904b171a6182ae0c57f228d5d6ebad962ca7831b349e054738e6e24bc21193229eab3d54bb896c52b4660227ded18d16825b14c7b8b2730114e0e7b3974722b62c9a882cf692fbe48f48829382a4873da4bef923d28624e0a8d0d1a1124d43c68c690f0ad8f31c4b6357e598e25f92b61cc712d85554eaa99242b05f554c62e5551aaa2490ab95cba52e553c1e7838b7c9e2b3c1c5bf4f499e0e3d2292bd25716f95f7e92b8b7e9ed3495c7a45415a82a3da2916d41524593d9ea0a8b7a9ebf3d7c7b352359ebe48d27aacf551ecd369e6d397de9fa73f4c4974eb79d6e24bac0bc5ed0bd6605a6dccdb9124d540ea81892ea633560c98c51619ca64582924c6b924913a5e74b89269cd3201c73455278e6e4f5aaf9c7432be5486690c96609ef73dec4975421a8422482ba9c6a92ea54b6696c892e9ec70a847b15643ac8624baa64c8cd29914b7e40292deac5b58b4497587f8fe661fa97cce4b25f1550eaa1892eb03f3954c0f51efa3de24ba863d0c7124d5816b02892e9e130ad4ba550b5a16a24bab89c80b2e254ad66d092b4a1af1b0486b56af9c965abaa4ac7d729721ef281ccbaf1ebe48d492b8921156640e49e694951e12549c78a85d92ee660bca0a946b164d60de49693ed1e9a60dc7674fb98d7e1d047dc540f8d72503a712c57510d23982a93cf092a4d41963619064a5330d3494c55279e2a549cbb951bb8d764bd29c1d7731e29549e5bf9430af1b15fcbc6523b924a2e14825923aa31b3d5491a529b85624bfac17cb7f16f644a2c07c925170a412cc075105924a2e0c89a980e9e133d245bf923ca3df2014a2e503992422acc9e690f0a70317ac2f69602a95310e421194a8a89b5d84a2658978fea47caa9ece29276957ee2bc95fa9d2f15e488f55fb8cee57ea7d5cfab1251431e32d90c6acd759ac06e58dd9b4a6372734c6cb28c93e767ce85530b7639a474b4e41848a39048e0539da12a6362a4cce29070154de28694d32a6e5192b97d72f12554d2687a98d8a6af4c9c9ab54a380fa109c0d494a2ae133dfc06597089f4321fc7ce521d9242014479b52219b4e367cbad98a2b1fb04c47688f7f31f948e691c85091241528603e94a2b1030f14bd65239a4726202b04c923025a0574b0494a12f59370649184212b2e057ca918dc0b25f381c83851eda3da24b2c00d5971efd5e46210979130b148e691c892d300217bcc97945f0a1214342878f8b084e01f4910921d29a615547d093491f426004a2f9239125a4874a69855524425794213850d0a1e3e2c28482a50bde64bca4c939d2a7a5a741af92fb312e4e048f68139125a5794a4c97151db201f421382a5315e40e476883c3077e47bc78481bd07f2083c10191812212441477a982f253646fa9ced45f247224b4c5785092bca4884a4c971530023e8490e94d31db201f42138929054a17bcc978923040e05849ce95f51c32463449682072bea1ae403e95e5084e0a946da952706024e0cac48e291d9a46ec71292f7006a3ef407094730212))) (q (q (ReplayFast.packedGroup 6 0x5f64a76850d0a1e4b847678fff1db204e4bd6818f256657fc766808b2a165fcc857514f92460584a9583c5124224acb97825100a2093c8a792b32fea5eb409698d8ad6b417449796b52bb224bab5ac9231bce24ac0b0952b078a0d7c49080af069a5c5423182b3125a5ad419d93c908425824ab992a7020e0114bfa55d9a0ba248449487c3124602bc1a6971502c20f1436195d910c21a74baa956cabb324a43e18923078a0d7c36193e72a7a641cbaa57a98aea21a4bd44dd992561ae44978f911f1a232c6ec5653aca624aab03d6071da153867fe94e0a72f4e5caec95c6a0bb417497a989f263715fc8e95607810e581c98d559d9b6636c46d580af2b39390e721843b2ff9430e86199093015417649489250d8652dec5b94ed2fb154f64918423040e04dc9c2953d2d454bd697a892910d224ac2ba94b6a5eb24ac49486bb25ea24ac49493f920ba248ca7d892f224a4adc22289210432023cc0a96492f3646641a698231ec604cca15830308be38d46e05649a0ba40ac64a892b1252449c6268baf186e2c9c7b08f6915423d7cbef923d2482491c49093cd15663d9c89497732c72611c92594fb125e449404782192c921aecac593f919e60a944919391088a35446928cb72ae23fb46208c572ed25f9464e92971e8651ec9ff8cf7287e4114781900b1f8a413c0228d032e9a4ff271ac3c9289d3c0e781850f1c693fd62bf8ff4a0bb24ac494887d20ba24b435d958b319a14243ed97172e3a1ce476a8589094a4502c66c92b125221f4a7d892f05661aec4919125088a248494c91990432023cc12834d304602bc0228db11b6a04cca15979f021a633449486bb2b164fe443e8629226e185430984db220650dc40588072e423c2c7d78423070141766418c4d125624a48938baf186e2c9c7b08f69125a399c5598f552fbe48f492092472046248465b8923272253ec6a88d25154259249e68f6722525dccb1c980527f233ccab88c4118ae5da4681905cadff5c0cbaf55719eaa2ebcab88dceaca73e24b298ed2a24b24acab88924a0bb325464e924f1fda320c82e892cb017602c89252f5ab1615fc97a88072dfd55c62bf97c92fb162d6626892b30426122928c67322dd4f861ab93e0a46f24847ad91c6a9f72014b2d8928ae8f4ae48848f5aaf2f2e347b397972e8d627632b989ca7df2494476874b0e9a3c2c40285e522125f6cc90946321064fbac85cb9b32162e62ad8cdb51b663c3a72ace551cae56c272dce5b1cba56c2be0cdab1b5a3c3a879d0f32f8202fc98956b58afe61fc4945849b00a61248d951cda39a24a2ae3d5c728ad595e4968c852056595aa63c2a51f32531abe1d7c312555e5e9029796a9e74b4c43e94f32d6a39247ac51eb924a176426f862923d551e61a9947929f54d4e2869352a3af133c39991d69d1f534ca1658139cae3974c09537dafc64df28f4cf4d23d14a6694c89209e470cec98e82731e455ed6bda97f6ad935b2464450679682419abb3d347203141562f2892e9b9f2e146e789249e6f4adc79b8ecca713402c3ed9388b1b7636c7684e65ae8e39926f3c27308c6379aa21ce2f2f495106139910ea29721f48a556c5aed25f92bd4c87d20a2216ac62d8c529cd5006c109400a36731048d94e698e5e39a26e7d7471b9d5dbeba397b4a9bb0d94a6e50bb82c6058485d53d78e6e4f5a8d9d82f2365458e7c59162a0a7414c9a74dcb878a24bc1af975b1c265a8aac5c87d29d1370ea7b87bcabd31d344768fb51f1657a2a1ac6f30df61eda7fec1a51ff93906720892caa47548c1c150b79c3a389c9585893b12624ba8fad1f5006e248a8fac6cd23ea42dca1a8887073e41bc42a857f124d50d6a1a83b92c3542de8fa86cd110e42dc6e191f5175e36ac4918daf2b164acc44386cd1b9606746e38921164e16141dc8d2510a25dbca2f80af15425ea4b62970caf533d845598f552fbe524459c98092e8e44a4bb98f69247a48fc49097a92882554ca218c43305e415465b8cf3124e35444438dad1b563c3cbb3965f2efa451c2db8f25125a320c5b88e8f0952183c7938f031e9a46cc8258b85192a1c0c3da9777193a48dc6268c3924a25da4c5a95a12ae142dea1a839f20de21542bf8926a3eb249c8fa958b0d9a42dca1a8dd11b8e370c9038923286a16146d58daf2b164acc44386cd1ba206746e38dc31242597425485b72212023c8bc5207a8be161449091472212023c8bc565d8bf23f84b2e8edb02ca533a8fad58b0d9a42dca1a8dc328be248c2c28dab1b5e4acc4438dcb033a371c490892f011e5d9cb868445228e3c94b6291f50ab2183c903919f2c2606e48905443975e2ce4a2192792f8e2e1285bc92302da41bcb61888710aa15fc4934dcb9016372ca1a839920de42da6e5c80b0b0a0ecc428558ba35a562c8d34dc39b86372c8d691a72b17248c1e288870b0a3eba6e5cdc71ba240927d7d06f1f5e24a26e1cdc31b96409288dc9231d9a4c049f4575baeb624ba6fbc1311bed3cee49492811e7624b488d81671246249c9408ed52b16249c338903532420d7c1dc962aab17562c28697baa23724940d292189e77059c491903525020d7c4938ed51e7619dc28492153162446cb1d892528e65dda79dc16712464a044938ed51e76599c88d89252ce2562c28697ba9e77059c491892725023b5479d9671034a) (ReplayFast.packedGroup 6 0x496e681925ca5cb33dc9725285a50a346aa3dd47b24b54b96a3d8d0ca8d3327c658524f993a493a91ecc9d19613da67b4923c9e933d2491e52339a9e48ca918cd4f246148be6a8922eb00335449194e0f9aa248c2c3dd87b125d3ffe8288ffea66b36b499a5163a2c624ba7c2c77f1f0962762ec989cb027196cc0951d7a3ae24b28c4c35f231161d62b69874a4a7494c4965903b206383a81cd039124d369e6d28da6a7834f0449551619c9e4582afcc4572bf14c6e98d89269ffb3ff44975017a02e24baba8d7511249629e1e498a6a36b068c8da546ba8d6249aa0acf672829477e1e391dea5f3143c97c4f679ebe3d9aa88c65d10ca5442867c921020e011477c4e259c4a4c4c8d38585219d510ea2194d0af2363b42ec9791211e6004a34546d92561f84a3689250bb223d4972577184824b0a878d0f12ee1435676b92b721aa3b32926d023249952b65938f5eaf0724a461b9782a133032c8ab5515aa2a24aac76d8b912515d9e49285d92ecd45968349106a43b0f54ab487bb28be402c90e916531d956ee284945f2b7546662848673260d63b680587d331d954de28794b92a6d591628487d70b0e213c2c494b90f65441e4908509220d540649782ab2a0145be49087db22dd4b9633992e49bbb54fcc6c50d9a0de43629ebc2a120924f2291dcf492475406e98d901aa0bb4a7419d8fd0a037406c82e93d7313e24acb888928a0bb41749eb989f203624acb5c8928a0bb417449181612a5624a46ee905d27ae59144904ddd925a4f5cc4f892b0d72406c2f299170e6e1f0c6ee923923321ed2b22c92302c24fa4b22807d30f23864b0894cf213143ce4918921256e60548795807986e24a44958c4d224e601aa34d46922d14f5e492901b0bca4f5c339857f24214f5e492901b27ae1794a5690e920364f5c91c90c6a7af249480d93d7125a48dc152956723dd48de9eb8923124a41740b0952b125248dc9eb901b0bca2484492905d125223b491c95212ec6588c4598923078a0584496842123da600491c952b0afe6484be6984b1eb64e347cc929d1dbe0214c5990b9256244c478b906900a221fc80095e92656594a91bd23723de24b482e892302c254ac1e28921124a406c2f29679100a15fc361990f27de10e4c4e91ed30023bdca2f90832bc23be48c090690cea376277bc5e5313a10e48a397cd0cea612c9c691171f320214c5991310f9e3bda91bc921125a249480d80af067659e48f793ef08725a8491b56239242417449183c502c224b421091ed30020d7c80d92390bca588c8af94c11eb639c49c992b9008a582488497f52fe15d8e496842123da248c0b0952b12420d34057833b2ec65d1c73853d7924a4f5c80d5083924a23b42f286430c8214342878fdf1f163ed48418f8ca1b324a43e190d8af5352b4bd4501ba036621ca8f89291c8641744978445205a24b4bb0892b06be196c35c85090f861f6c6e1931f2dd5406ea8f9887125e24a482e835f2036390c494951f313e24ac32d94ad2f51406ec4f892b1242023c10c892f088a4174b3885d9263e3dec80d974f1eea4f2c7e25887aa3e24a4721892f20ba621cbf984631256142435c8db7125a553c90c57f3afe624b4494988712564174a8f892f1c86196c90c9671295a5ea2bf9d51f1242023c10c892f20ba118c494988712561ae422297f32ce217842ec92e31e065d3c8058fc5279601147ba94a52c0d5fce49498871256390ca56865b2f51621ea8f8e430cb6523cc4f551f924a573c721578398825e0abd4c6b92dd61434bd450f392420864bf84f5b92460584c258e70abf30f1cafc4e43a636390abf8c92d054a24844918161078a54ac21091ed30025fc41209229309606347ad80c521e5390e82e8e43124a568c7218925124624bc490905d076e547c1af98869c87390c496892f20ba0d7cbf997bf124624a41e2857f2d6a61fc4959891221d5ad682e8e43125a24bc1af97f32f7e248c0b089212bca06a470c4e439252390c49596b52fb224bc82e887d2a421f0c287850d0bb253b4a7992e129a656ac7ff962110b604e449183c506be24a40b08207320e54f49cd961ca05b24bc152902c9c87417449197f3125e0d7c1e289212b0a443c138975aafe724a4bf9892d2056325482e892f1c8624ac5d7892312424f345938ab31eaa5ad4bec8aa11ece53846428c4d1ec25f7c89497733042612464e8caf224e40e49239023249632dc7a18efb2dfe402c35c85d91a0605846a88c3718825e0c822943f26b6342c92f857f10fa53b4c4e987f10b633cc4328cf71a0e4ea4b7295791ede3464c2596cd20521c5499756ffa0ba24bcbf9892302c224b4152842123da54ac2ec97d928be5c54bb18ed1041e3d6c884857f2301390e49183c51242058449682a5084247b4c00845708ba0144ac283532a7e5fd4766812d2f5a4b3c0c7818b25660d0449c80851c855d5e9619218afe724a4491892120ba0edca8f83a9125e5ad43e186c32fe653dc7ba97772eae3b64a2f96ff2e2a453abf9d6b5125e2484bf986c30f86417449181612a560f1422b845d132e17641a9834912b642e4bab892b29da143428787351e9a53cc7ff855502725eb40c6818f031655fca8e95631c760e04a14838f318d5fcebf9945f2fb15fce491892120ba0edca8f83a9078a24bc22b845d132e17640b09715229e)) (q (ReplayFast.packedGroup 6 0x3bd4bc9545da8ba24bac74ce4f1c9263a272dc9db22f944ee49688cd227556c6c0291b32b62396cb988dceaf6b3d9c5c65397afc60bc2c1fc87f307d539e49284df0c52539a99dc8f50aae19c499d50bda0565fba928d25112414bce6d589251b664bcc4b790bcb0a36144492526d88c60d7cb53542387920dec1c08e2907123b42a0acb71164a3d7c5bc8923282a3d5cb0b942316e249b4b0b9371272d525e0f39496acc717bc88e57c199325f04b9d534d925a0a9403d8305238157ce12795f2ac7f24945c2904b1ff658fa7eec9250bde24943388fdca1cf203c873514da0a245327d6c56d1f593eee72785f31fbd530eb3881a529855bce46296f2b1bf4424c6f4ffb96723feab40d06f2d013c7e8348f4aa18741dc8618f1eb07315fc42e88773071557e815892d3216557c7dd50c9924243249a696629ff7248c592915b1ff55e0ebc18c88b1db5f8c22290bea13b347484e545d8fea5172b41d68331da5ed49f594149fcb1a9c7c5888d1fc963b6bfb968397062e3449296172d0649b2a44d235291143a678a9430a13b51ec84e58079906601aa0ec2452839443649488690e9e1d44886583592420d34b8a53f7a7ee3d7a87ccd2521f147ae68e9100a03708f47684f418a0e3d027d6c8690d863eb2bd8d7b1203647acc1a8928a3d747acbd8901b21d263b4763944d1d8e406cbd894b112515136495944d2ec254ac49192b71252248402882190e5a1f0c361921c9d8f47acc76901b2f6243a476397612a2a41a494c4ec79246379ca8a9069253163b68f598ed203643a41af89212f621cb449285d91d8e428c4918161078a565c7cd892b07aa014449486c321ae5eccbbb94d32b56402c3e687d528be53b42aa95af321e04e4c3e8f7f2f5619743209766b0fb61f48ff98952f0d3e6e763901b2f6252c449450a3a03623d4396976121463e6c49597c32a2a5c643e986ab2e0e39ac7348807274e4c5c3a9875530263b4a763d01b124a23d4bd88ec721d247acac589231bce24ac355887d1252435cb588e8eab17406c49291eb2f625d847cd892b1d1e24a28f5d01b2f6247acc1a8928a3d7406cbd891eb313e24aca8a86cd2b1641a494c8f2726a6143cb0151eba0365ec449091eb00a26174494892511ea3b1c2ec872d0d86435cbd997771e16402c3e687d528be53b4a698e61321e15544329347318a5d9ac2ed1eb1252406c49288f52f623b1c2ec86c321ae3c2c730886510ba61743e687d50f524d1cbed974928425b4488a893b1dfa3bacad2881d10422142c2ec6c32f62406c4928ec721ae3c2c730885d10ca23d42ec872d2e02143ca69985d1ffe155443d8f1b221252dc8e44f1baf621f0c490834f015e014449285d92036508478d8efd021a539c312912f239e4d1a8f5d01b2f6224ac366958b1d1e24a2a5bc5fb20313a3e86b8e8ea39344248c050a38daa1b4c76390a2b00724840579802af63406cbd891c923120d7c82a51c9af62202cb2d8928af634c6cbd8989f239143a649785e524dd5ec680d97b121d2249480d874323de48e4bec50e9a1d24724490892331da24bca5b83c52b0a47ac4968421124636cca2196091ee147ae49798ed21d2248c8e494b7125a24a40b083c50d86406c49288f5124201448f595f92a5610842ec8f7f219e143c286945f29da519c6d5970f1bae248c4948161078a1b0c6d5970f068201e41ad92450e8252e47ff8ed902724e747e397ad06f60204abf82c51c7e47da6ebd0431bae020415682c32691433ebec8924a8cf406c49288f50bb243a44918ed125663b7401b94671ffe1d049e790cf31563b4a6ebd4ed28be249447a8f1b2086442477e8dd727f650ec2aa9536a96f24a436194b71249510e49682452885472680d892b0d561f4c43e86cd23923d6c28496dd2d5e1d0c2f288eb100a411c75a88c31d5a4af488b56afa0363d6cb57892b0d561b343e9887d23925454834946d2d2e24bc28486cd10fa43a4491892d2036405ca8094e90662525449492cd0dba4824a5790512c5e43549925697ad2e4d4c93a90512c8a216c36e89289eb7406ca8a906912561b3443e86ab0fa643a4491892d12423d6c3a185e5282257f440290bb289252f49378fd327ca5aacace9791253224927add0e9203624ac35586cd0fa621f48e4951520d2248c49698ed125e3d6c8798921125e24b4210833b05565e6c057950112520cc4193845f0e364b3481290ff1e6e0904bd297e11bc638cc1bd50f3a1e649d27add0e9203624ac49285d91eb663b4496892f0842248480d892b0d561b343e9887d239243a449182ab2b3a02bcab58161078a54ac49491c30e3643fc76892ad048a53447179522aad724ac36694b712493d6e93a8f5b29da55aa7adc92b0d9a4d4c49786ab0fa621f48e495150f6650d4a7c8741253a3c2cbe68f5aa4eb24ac35586cd0fa621f48e4951524ea4b12a36d01b12561b3443e946d125149d649586cd26a621f4a7487d30b123c2ca5c9051295e49d449452c5af923984a1a86dd12515c3e6d8970e9f933f2496250e9a1d2179480d926f2472431a7e9c7430a1a3f4a9f2d3530f663f4e91c8fd2a1d343a432d948ea1d343a4c4f95cf124943a6494892b21d24f9449696612ce25ea29f2d5cf12494fde9fb93e4af53196cbd452379c1e3f9a874d0ab1251395664c8e552e7543c67aa93f721e1) (q (ReplayFast.packedGroup 6 0x377449586b9297e4d4c2bf84452f6e249c7f5835f054a1084b389815035a37748f6892912564a3c1e2977d230248e4107902d20a2407c1dc90df25173dfcb3884212efa4604a2f820f2bea4a2c91480352ee158c67f58929124e248c2b4865b230259c42f285e10bc6417c2229631124e248c2b48feb0cb646042f296712cc158c649687c30e5a58c43dd876d1eba1a4ca69977c9fd724a449397b1221219dc4dc8feb2eae24b4a4189292eae24b43e18feb124e5ec433b910930ee41a4758952f2a223fbc7c283c53135520e94f8445011e0d4c7959877258641a40239483233a4ec46fc975929ee0acc7ba8ed91bde37ac43f91292eee3fbc2dc95bb29a60f1476886932f5a093c7ae85cd0ba641e2c4dceb11fd63cac222835f2eae24b43968929124e3d74a1d869331364b0ca4195f71bd63b64b2094d323ae502c76755f7b1364b0c7ba95f7242660727c2c72d0f8619e433689b9294e1dbc3b68f8510f23c743dd95b90b713ac67f58f2b06a6023c222835f2eae24b439689290f86442475889270cee09cc23180af05664bfca15938f21320424a97951124f647c4c0e951d1dd250eca538f5ca427484c21c96d8aa0b5004a829804aeaf3fac79597569fdf249c491865b13721b0c4348fc129da201c7f7988caeaf54fcbab4eb188ba0f447584feb925224ac35c8927111a3fac7df9219221219dc8cd957d125a0d7c0478671312653dca8691c51256249c49486b9125a1f0c3dd945f292638841af8445034a42dcb3b4e21a252248aabec92d06be023c22289272f6219dc884892908c602bcb6d9823069a0accbc7957d2d5a4e3c71092612f3e516c18b9736a33724a449687c3088a249c495888d0d7248e439b88d11df242e4057982305665e84bcf5219834a486277cd2392811472e35c87c123953efe49398b91251532e82895489fd7249c495888d12521ae43388677221240fcaea87d30d5641a47f5871b088a023cbc7970d297e0bac16e8357069224b42109219299647b40d6943b04824d4ca678fbf1df240b40848f7f08ae466c701939f289e4eb41d491aea7d71ae443493eb1fa960064b991a6a45f60cc7685067a55e419c91754fd8bb253f272ad7931ca94a1ebbe8f2b2fa35d94be852e599324084972925b24fe4a0c94398011f763f9abe8c9270ce224841a9808f124e44248ce948330ee5f446fc91aaa45f383c7f34e55a732325472a53eb924e4faca464f2b924e012c0568f2aa47b579c9a99284a1bf04cc7e38e0521bd558661b90fc9e3f21fc76a8f1f277d42a683490a89e8f24942ab887f0afe3d1cab053d59022204ca7293d4a133484c04490989caf1f0c3a194d3281d395672a8e5724794e3e047982ca4bb5f2479351299f823dcea769776a6731b0c99c538992563fac9c48f72a8d33264641892d196e408ca348fed1e8644a4b32902124ba3294653938f245e1e44acf8fe6a47b3254641892d268a48f4be0900eaeb342bcbac50c3924a430c83b88f31d2560cec1989209cab320c8d99399190624b49a2923d1caa41dab43c3c5026e5a1c9b7514bacb653b436195690afe3984371935322aa452abdad48916725114bda4e598fa61ae43e1872d0f755156a2a825131b1620e5509882a7d714342878ef2b1072acc7de8b3931065ed6bda93eb2e515b7e59c98092dbe39649165797af2e4d8cb94582792421f6cc1358df83265eb2c19d83331be516aab0d56120a15cb664a902b2e595fbebf7919728d14a16a088f8aa0f74124492579795623d54bcb8920a203508cbf04fbb9c1e3eec880512ba2b24c048954fcb96722c9c7e58922a4674b94681924fa49e4974919907b1fcd40ce4739032a0f748c48808d1920f64a12b99d6172e665fda85bd0b721013f2e8108fcb194a329c9c7927f0f225dacb5f53a3a74647aab95c6a725a13d26b3e8ed0a19319c4495888d219141ee83d8cf2a7ef4fdc7a4503b9e0e3d229fbd3f71e295fdebb797f720765caa899d345217a44cc86551299e8644a28c2c7d5230953d6222808f29e943e6186907ea2533bec89455d592561f4caea5129a25243e2b0ac8052c2943f687e96c8a1f333cc87c4fbb9a064a1287cd2e524b648bc87c8fe6ab3f567c7dd533d8fb24cf28bbd17705e241a478b93c0a1f3383c87c8d0327153d5e91a90f12fbe50c45c28f572f6a3994b7b9860a46f5b14b9d9237217a51ea865cc852e75419e68c9100a46f40ac926547b9fda3d0ca3d5129af1249749178fe71c1e41ec894538396e24e0ca0a547bacca51ec9579129246d3eee8948e0eacc7598c4934e4b925e392c7dd4fe59c9a39447f253f7a46a4fdca44518d9f7a463483352339a3e48cac00cd1f300143e668f90f8a203347c88056839a3a48ca957cd1d300144a668e90f8a49f33e4683528799ee4a1ac17cc43305d48be692922eb08f611c9275023a046493a925d84724953d9e7b39128aebb2344bae52a5a69e582c952906f255d4e0e9c19682a677176499d5537a9da54da7ffd50f1ffd4cd66da9334afdb5fb4490526da4da24bab79d6f3125d5a061e296809e831b147a05199a332249ac4ed89d124d4e0e87893829e5f1cdc3fd88cd1e5d5fa65a58b4d2fd2432a878d0f129114e268349388ae6324942ab88f30d023a92bc9cc9520564d12786c7fb1e19595e64a96569cb724bc72d91829deb) (ReplayFast.packedGroup 6 0x3804c9755cf925a0cec929514dac9638a4b3b57b1af62249abeac35f2f9d49b6211926cac6324a44939631124a1764bea857f30a651dc8a657d5ac62249489a8b83124e5ec45d797d52c2e573c9e6931b3105573eb188925226a2ebcbea9617124e5ec4ae78b2717062ce45588fbd30122a84bcb57d5afaa4c6c49057d5afaa33cc494992b125a1f0c641980d192a249cbd89631124a573c5938f61124619c42ec8b8316722ebc9e697d90aae0d4c2bf86c32636614ca5695111ede6444c4e947715662a8478a91051ece5dccaa9887f26aa549c82885bb3066430cad998e51a0660fcb9888e512763b9cb4f846308ae11741dc8cb71fda4c4c814982f244a515cbf4838b2c9560be65b982f2a0a4d147a1966524b6419c9c590212ac23262b4fc927325624b4b1889252f6215fc2ec985328ee4144338983f2fc65f64a9395cf124656141af969f2c594c4e4918037033a4c4abecc92912561ae4c95892d0f86249cbd89631124a19c42ec857f30a65f64a88888728ee62742ab9051267a4b84ad98e631ffe58848d08e8b21d623947e6906b12764bac73f920cafab249cc5c8928b25764ac98d8920b257249cbd89631124a64acbea94e72b9e248c1e2835f301a0d4c2ec94770aae0a9433889290afe1b0c98d985310fe3dbcc88983320a257d4b45908f307e6164bf192f1205a3e641dc90dea9cf249c338857f32415f5649398b9125164aeb1889272f622494ae785d928ee603415289230ce224a449590c90d7222342bf985331724cf4bec8f6f23026484c4e905128be1974b4595b306be0f14afa983f2fc62394816992b07724bc486f8f98b01b249cbd89631124a19c42ec8929301a155c47a97d52032539c49386710bb215fc9aa8fa3230251dc99d85fb20a23ffc3479486a15b30dcad056319252249cb18857f26362484856929f088a023cc1183531e56608c94f8445124e58c498d89210afe24a4b6d82b3049e596ca7692869e57596ca7697772efa53dc79590af2fa1608e4939631125242b4361892b3056221c405982329d2201ca39975eb04758c4493892b110e24a43618ff530564c6c490929f011e111485687c32a2215fc05796db30460acc1a68f17266653b4bbe91090cda19e48bb8dc52f3e4e247e687a320261354bee529fa53e249c49496311fd642b439687c32a221b0c2bf98392cb64ce473094ed124641bcbbe94a7308a3d7294fc927125258c47f590ad0e5a4c6c490857f253e24acab2965b29da5ddca6e977ca53f24a4856929f285942b64939631263624842bf8929125a42b47f595d52aca596ca76965f2efa3cacbb255d5925a0a94493963112564074c1550ad990a24b449397b12c624c6c5598921279a24a4361857f175e42b4aea8cb7154240e486b965b267262e48c28e61229653b45938cf310ca313cbec977d2ad22e147ab866d0f821b74bda99052d9a30dc63295d72c724e646819236a1af249c8558922abab42b449689272c624c6c49089290afe3facaea90d729ba5df2aeac927125258c4361892b1fea221c3e9929f2baa4cfca7494b90dba503aa6ed65f29ba3cac96150d7924e58c4494857f0a1a143c8a6529fac62249c2bf97c8a15b249c49496312ac93fae405965aac6358c498d8920ac63249c2bf9631011e11147f58929124e5df428790ad253e0d4c86b958706be48e4a769727302a3f04b3885e12c5e248cb308f4d0d2655dcac28f7d1eba3c5cba983b905e65db47a48eccae4f249c7f5977d215a58c4bd8850d0a1e53b443f835f06a6517c98d808f088a4a4449197272b0a24b4bb283c51ed653dc39a8f4d324e3d2c2a99161077241a42dd813926ee0654bd64f6bac6242b449397b11fd64a444919585253e24a4bbe958706be48e47b597652e4e24b48c0887f06a6435ca2f931b011e1114c528f7d077260ec15c83e91eea3aa487a967d0ab25184917583b925a1f0c32e86c329da56cc91c887f088a60eca6d90b51e2e10e4abb97a129a63e742a9962122c23b0c2dd90732f153df649189272f6224a4b188feb2efa143428783c5215a5c9c49687c32b0a5d94a76923910fe0d7c2228f7d1eee3b640b2812d2d4a534c8f497ad0ab21a4c2dd936b2dad42b6493892912563facbbe850f0a1a42b4c0a904f0bc23d34b81962ea09f249c7f5977d0a1e1434494892b215a60541af9473124e5ec47f5977d0a1e1434494892b215a4a4449183c52302083cada981506be517cb1891c5209e474c15c82b7260260a41db970329a63c7cb4958299fd65df4ad19239124d474e49389292c6224ac7f5977d0a1e143485698150f8654441af88870d86474cc1488d508c6629483594ed2b6560a6495982923a5413e0478445054a1084afa904f28e242bc76882c72b8560561af84451fd624b4c0a82a508425edc8f6967123024a441078923078a4a2c6d88133276a425498051d392521ae4493977d28be5ec48e9808f088a471417894711e2e5e84c0f93d920d2023c2228929238a51c49bb8ee12f4d3d261868f48ae4f58c4c0a808f088a3facac2929f06a65c9cbb29093260259f4a6390d7aefa474ca2f947ea5174a2c4965631924e15fcb18892d0e5a24a43e18feb124e4614361951121ae5df4a6994ed0bc256cc8b091812b6a4454bc55631ac6224a44939815088a4dd46ee8927317224a26eed7b7035a))))) (q (q (q (ReplayFast.packedGroup 6 0x470c8b292cca5d36144aa589252f62081c97494f70e5a1d143d18741125a01f419d8de130a24ba439687410e8a24a4496892f2a4a61b44954de1924237848838e0b25ee24b4497846328965f8c956967129863a3488e52ad925e24b4213807d08c6081ca96945301664ab2974d2e930a224bcaa589251d5624843eb8929281e614449789210fae118c79995210f7a1f0c496807d0556109ca2582e72221503e495940f285a1aac49696250566109ca6c4eab9252470c05792e930a224bc10381611d560c6c7c382ab02562184a90892d2a3250b4ae2892b1c3e4accbb091ac9d576144974954b124a23d4755942d12565604139834f00a25d8478b8861202259ac09887c3324a081c0b08ee1031246b4c00951923261e9c98b908cacd7218470f9925015e59ac8e180af125e118c1038161031a00dca1c8fbd235a01c421c81b32a5959ae1038ed11efe01dc361966a9d57470c4978463125a01f419d842728960b9c8df51e7925e118c1af8de7125650b449682ab3256479a974c9290a1a143c974954b124a23d4284892123861ec43ce945f30a224bc1038eab1db215547c3974b27a620ac43095cf11ea1ec43ce87a9324a4c5c73692daab9f24b4ae7807d067650eca729190a7a74f4c70b574ba60a4a9c038974ab0a36144287850d2a96249491c87431de6506ac28d851124202bc494954b124a17bc47687432f62081c8c4954b124a3cbcbd8954b124a1d0c4949851124254c4a6a85ef11da081c15584272a4a24aca07931b2b1252b47bf4f2f9e5e24b28c4c137078a46248898ebb25ae4dbc8588743040e503ca16929d125a471c03e8e06a16324ac6f390b0af7b5484aaa5851aa9624942f7867330a224a447687432f62081c09b83c522263aecbde953129aa379c9bd81bd2a4224ac20496752b12411abded7b1040e0f1409b8ebb2312142496b967520e206f403b98b12099552e494954b2f6204dcc5e892d2f7a0694b38942d2492143c75b554baf7a552cc014fb9af62081c8ff8137078a632475d80712cd95ef6bde8fb908c624bc3a192d911d63ceca5491130bf24a1296cc6ab125e4b643a194110bee17e497389289f735ec47dc8f3b026e62f42118439125a1cb4a8d4fb9af7a24a47dc986d1bfe3b5c9c3892d31b64bdc84958db9bfe3ee4c36892d30364e1a6ffd2d3249261b2bded7bd300724ac1ea8921300602bc70f8051043237fcc6d57bdaf62142409b98bd12525ef44964f3baf62081c8ff8137078a3aec8ba51ff9252249c8ff835f215224bc79d93e9278a5c4449551ffa29a24bc8ff8929124e453449792d72d6617e42fb905f086a24b4a3987c3078a411cc358e5712423f84a69915f011e3b5470e966f1c4638bc17997e31c4d47fe495834b2be6093c9079667078a04dc493827323fe462c43f8db3040e24a440283ad293e5a1c9f484392b3210d4a5495352ce2179449697e30f865be4a1d9461047e5034af78ea89c4f2014a544e1d9252249c8a6892f25ae5acc2fc85f720be59c421a892d28e663443e18439040e50ec70e823f1c4e503489e93f1040e249c8a6892f25ae10d4496947331a25accb3889290f8610e4a1d940d227a08fc9078ea92bde07544029535069651829f8c92b208e4fc472b892129a6457c784808f05e6075475452d7878a04dc96b936ea153483c8ac53c5878a04dc10382731e764f14799803527d202d4490817f0ad24efc33b90a89bf7599c497920f274a50141e282072cda3b4403f940d286650ec76a9159307a59bc6fd8ea8a787233447693c2a1e3248455993cd21e1509e491957f284d3c260388f08a49724a44959127189a30dc64a96392496611c8159806aa234cb498c8f0527cd4f4e1ea93d2afb344f40de84392ce245f2b7dce612833616c9c254c9826e5a6cade559bab36389ca645033911640ca718ce2724a537c63a1892ea83b507449651b7925a109c15291beae5f24ac1a9972ea84f4244bd655199e0a54626f2d1bf272a3794a1353c38bde4f0a996d32d26316206c408922a7574eac769854d236d499e49788ed31113cfe03b96869d3b24bc2f788ed0e6e396ab76c923078a04ccbd68e051f8d3afea3b8fffb0a63bca8eec9230266202c1e28fc7101a203c70294df206a5eb2a7fc20f040e53fa7efc6710bde23b42bf8fdf2c6247727efc8051fbe15fc33899211dc219c42ab857f10fe16ec47698890e9a1d2c2f79187301a51dc8c087ab28c63ffc75f96ed1d3a5a2c40b8f3f24ce37c28eed47730a64604779860b230d3f7ebd885ef11da3f7c8ee92391c614776213807d124604c4ac994ac9fbf3f7c03e91dd0bde23b421a94189c6317bc3389306a833248402883532f2a52b449194191c625bea7efc07d23ba248402885ef11da143428784351fbe3e2c3d583532f2a5f64a56c207026206f40fd90eaafb3248c49488692ab547762f797b100fa19cc28491dd086a5f64a568923026206f40fd9416a95b17bc8cc57d983d206f409891991245477610791dca9ff53fc491591fa69e647cbd6580d924e19c4ae0592b925a0904aa657978a123f4282ed05d12514eee13d816b27755706ae089269c1700dc7054fbd820e00dc1039439280e0cfca0658019e0a248c10398012b1d620e03b810501b94f9e49183c527cd4c6e057833b01b964be49198792235488621192209c03) (ReplayFast.packedGroup 6 0x417c868879d2c153f36495866d0cf23f347c75699887202bc4679699119a24b4103833b0542564c877959b31f9438eb1990e3125d41263a5874d0f5e4c0c8a357e1878a04ccc34843922020e02ae2d36f026e081cae294232fc2501ac71c463241e638a849d7e3200657948495633ac66155cb1990492cce6262824d6670566118c82491232fc60d7c8015049ace258b2c4cc5ef11da448ab19c925034a1114b195217924a11140d29632a2a3059c05a93be9d2319dc443857f1d21572eae59150af8b5f1490b892f2e4a09cc49598992de20cc4195827b0aae22348248dcb2bca424c80195d32fc61a9cc0b57c5a092249290bd8992092438ac4cd899242e17bc8248924a42f6264b388efd06660cc4195827b242e5f12c4cc92904e61b5c82489250ce26264b18892f282e4ecc31492eb0f461ea4c3485ff2c316266b929049124a19c4139892b111a3bf41998331065662644948331065609ec76b8e751cf64a9c9828ed7254e09e49808e7b1cea14347288e491c9e081c82489250aae19c4b2189211dfa09cc4958333063a0cac36b9417318623b4a2e92a7025609e4980820712520ccc192827b2126528c983892d211662048a6892f078a61a4b598f28b103592cc4092b52a0d5176a2e98691d1210e475e880b21ea50ecc80892511da24a43e188c91d91640649699011cb54c164978dcb21264c14a51932912596266c4c94171fca23b474092d12606203c7ce589984e624ac446827b125e372cc4c92a721263b64b9595d29f933f244974ec99d924a92b21c2732e4a590c49587db0dae57eca1292d120f5590e270907aae4b5c94b21892f08c609ec13c975aac875ec4b219725244224bab21d725125e118cb218da11b525d6ab21d725125e590c23195031e66424c801843b066e0cf4220957f253a5c94497846323865ab48f8992502c24b5480281372b1d470e993892a9e6724a4b5691f12e4a24bc23196431daa3ccc8e192cd1256248483493cb25a61aec2848f8f06be4c34801887d124a5f8c339925125fa613aa81d725125e118cb2192ff1242540c33995a31249540eb92892f08c658b4b92892f08c6590c97f96ad23e205840d289252a063b5479992cd125641a4969916f2d3a4fa2a81d725125e06944929671124214248f896ad08c6590ca818ecd21265f8c76d911d109260f43ed8f0b1c9e1ce490d84e12f965b4ac1ed725125e118c42495211db60694492967123e25ab449583d5069660f4a208251231641bc49487f31e1647349b38ea50e72486c2a7908cada71fccb6951f1ae4a24bc23196432f6224b419d94a323e224b4bd8807d2e4a24bc19d91b705fe0c0c95d83012c86109c9ee8ffd124a528c23185090ce64bdc0988ed12776512c22082db05ca4f2419998dd254d4f269dd8037125e109c19d807d08c64f24059952d31624284a429090a5ef24b4497846325ee5ec44968207084e01f40de97b9067646dc17f83032576477c0b08441316246b4a13803703ea3e6297bd2f7289547c649095e5254e4bfa9ddc0b527755ab6b92892f08c6590cbd8820702c2592c09b83c52cce108c1af92212d5a3aec49291f12c564b048a692a708820ef49ef857f22394f7e1e7969b124202bc1a697e127be4ee4ac6984d2a2e253c7725725af62081c0b09725306a2494704892d0e6e3cec21c8de71f725ec4c1a89251c1224b439b8f3b0872379cc28991929aa24a2c28d835124a6144704892d0e6e3cec21c8de7214a4bccb2198652d0a60d449298512c8638244968737214a619479d84391b5e24a4b3f9923061a431449556859da25a14bb0892b324624a27dcd1ff1f7204dc1e296b3280a41349598edb12523aec0bf85f91fc25d84b3680bd018e4bec4958f412fd95a1610381612d093cee704892d306a2494b9296431e765ec49079049040e04dc1e296673192456475d95432bfe52b279dce09125a5ec4c1a8925040e05848ff8f3b026e0f144bc81bd1d7624a403b8ed1209a409cbb080bd018e24acc9197ec9bcf59c40d29868a95b59c48ba555d826e06f2704d835124a5ec4103807d2cf557c633b928f2be1427e0e3909f02563e647048ecd1c225572c1ad835125a17bc4769643295a60d4496833b2c86379ca0e54ad924210d4bd88207125a01f419d80af31fe46fc7cc81312b2652b272dc92d00fa081c933917d1cb6202c21c936f1c0e4f6aa0ec20702c204dc1e2941d259e468a850c20702c242848fe4de78bde4662c1ac737306a20149335835ae4a60d449499231bce24aac1ac9212bca24a484998350e6e4f0ac1ad14d015e60d48268de72e2224aab92d64302c209ec01a80b523864eec966892127961424b928ddf20ae4f9a6efd7b1040e24946ef97bd12515c968e1892104f63ccc49597b1026e5c944908509259a41a4799892b1daa23b42f7867329d613849878ef3217d4c3e97b892cae4b24944949923317a24b26efc92d0676377ab21d4f706460cbc15982a1125e24b44029267124a590c7999725125614249878928ac8753dc159892f100a499c49282a1125a0ac410381611e42429c76c814102563ee4b2190a50bf2450c49089293246417c49583c52ec22184a8c9166b0a3614449792e91bce24ac3e9916506be04dc1e2842306f650ecaa589251252479ca768f2d2a6d4ca69948f5325d94596aa5892504f6)) (q (ReplayFast.packedGroup 6 0x17dc87189210a1245f49968ee3125247fc3e1905f211644ecb8f9915061a54a475c87930f2a49ac79e532dac6624bc9eb85ef124a1794824892d241e438cb78892b0696081c2fc85f72ce22484be289290f865014768932d08724f141e28ded026e5a6cb39915900fe41c4a4b8dc9219a0f341e894c932066304bba97eaa65b5c9487196f112560d2c01b8edd2c6624bc9eb85f70bf2417c2f78925241e41244968207124219dc1e281372ce646f443f8569265a454c40696ef306e1a4c7698e852c5159ce82f967304a24c04a8851bda34e587c8de517dac6624bc9eb85f90bee438c49098bf125141269eb96331f6e24ba9ebd0e31242142433b95c09e7f10e4b1a813727d224b4c5d9159119a3cfa871d633125e438c9eb89250ce217bc476904922f947ce21f91f3312e5f5c848880b071241b29ebc08f21c60d340579633125e081ca2a8de7125a0cec15093d723be01f423098ff2cfa623c3a587430e9a1ebcaf89303212e45a4c20907f221219c49b98ed102625b9c21f91f3312e10d4beb880b2845623eb1990e330d15b9e0578207067601f4c7f834d0542023cb7390a7006a623ab3ec92d1f6e24ba6f3c929125e0d3490794550e6e6344c348de72cfa17e42fb8207011e02bc82f94c5297661ac4069465125645fcc6c96732fc604ac17995a72c1a071c18d962931fe43e2a5dc92f0e6e0d34907945531a261a46f3967d298a17e42fb8207011e02bc7f094d326063b54766812b038e52ec0578fbca97741fc8ff94bb214a42bc18d82a1282658a48aa830d2ffe24aab3ec5f90bee4c0410380af324a24a48ff905f0d260f1409b9511280a3f8476a8ecd1d5242a4b3e90631efe5b0497c5455925e3b6ca2a901b0e6e61a42fb85f91fc25c1403f807d25263b6c98194d305625f14a1d892920be0d848ea90dd1e2e24acb2a86db22a94a4e9498928a0375154158920f040e023c1a680af125e24b419d807d30f263fc80d892d1b463b6c3a1874d0f5e3c04981907f213e1794a37919d2ef9406ec34909b1f324d9480d91b8ae0b1cdc76d8207015e5f142f285f70bf2426c7f094d326065c14103808f069a02bc19d98ff1f324d947689601049a5c8ca9d5705a872081c1a6966d0e6e0ac449491ff049a1f0c82f970522765554809876d2ca151561588da91db6483c047834d015e24bcb389455125e1cdc6f35455925a61e4c4b8de70e861d343d187af2be25834a2a93031e2e24acb858929111a615a871c34d015e58cc49797c50872438c0479699078a4c4439b88d1040e47fc90781372d36516c8a890692c6624bc87196992622234409b920f23fe081c39b808f087202bc6e3917520fe59c40d081bd00fe01dc768903f12521f0c7028035018e429cc868edb25553816b928137040e0f14a0383611c7a4dbca1d8e05234e15a4983928d23021ec4c655151a2a24564b6790fb1db60ac44948e110f863e84b388979037a01fc03b93b72e1a409410d81072fc13e8609b82072c6a023c8ba90711bda041c03f8103219a073c7d09738a1f704dc10390a722ea41c475481070396040abf0d7e11efd4ede9db95daa8b75a6c09b920f23fe081c1e2808f069a02bc49797c5221219dca2d90fb321a3b448ba907f2ce206f406580c71bee0d8494d84612fc137de9808df702fe5c6c70297e32e264dba955d2ab2bb5632e2ce9190a80f04dc10383c52602446c0bf8569032a3e0281fcdc7026e081c8ff907f037a01dc7689175034259c483480eb03ae24a409b8207037a01fc90796350e6e0f14047834d0f8640fcac298d922b23c847a882511f42433281fc137241e0f14057903f280e24ac44682070636632cc128fc30f524c2c9838dfca80f501c15891d11c79501e7668035280d3e863c382fc9b8f41a409b920f040e0f14b9280371b8e587c494817f0ad24be49808edb1f42537a988c92f2d3210e4057892d2c6a3edc46588c72622083c8b485091c7243ec884857f230138e6497892d1f6e083c8b487af0a121ec43ce87a9040a02bc1a693d708b61184494963505420cec0478e390266637c776817102de4424bc7990d20d203249e38fcd1fee50ec1818ef1323e0f349fa98a6b1bf24b419d8e39026624bc7db820f22d21ebc2848205015e0d349eb845b08c224a4b1a82a1078a637c4969635041e081419d8e391b4e04cc4978fb722d2143c3d887a9015e0d349eb845b08c25f1449482a1078a4a049df958520d23f34948918123ba5bb4bd685792e7e4bbc0c98ef49b4f04cc4978fb722d21ebc287850d0a122534057834d27ae116c23082a1272624a41e2808f1b4e4424338990d01924f1c7c58ff7287663d47788e0328460ebc8d24da7826624bc7db91690f5e143c19d83c5011e46048ee90350af25cfc93396ed2f5a380c8ac80eb1b4d637eb869025221203249e391811fee50ec81a98df1de14c46497892d08725a64b1a80af069a4f5c22d846105420cec98883c5011e5f14afa8e39026642549408035277e551c06d945902fe03b4a3581931c0610fcbeb5095925a10e419d80af2bea38e4099909508b61184150939312520f141a6975d00e64c048ac96ed1f8e508c7769315071a4424beb575d887224b419d80af2bea38e4099845b08c20a849c983c52eba3fdc06c942f28760c0ca27819328460ebc8ac83a32f5a3b5cc53948d2012) (ReplayFast.packedGroup 6 0x47a4ae58edb26023cfab5bd09b272e499c492931112421424103807d2d6d48461039211272e24bc84d98b9278a483c03e98791f6e201493395e72306606449297e3266a4e52907d397125e4c444909633125a483c27190e7317d483e9cb892f213624b4c6887c3317204dc10392112e4a4c4449086770a12483c407880d1f1639242be84a30d8a4fb4a8893d11f0256fc9858f05124a59c445090c123fe37ea7c5c92f101a277c4058137040e19dc2848f8b1fc240f498596b32fb24c1cb43520fa72e24bc84d892d31a21f0cc5c8137078a48449e282072e4a4c4449086770a1258cc933892523fe42a49078e971dba01fc03b90cd1d0644b4c738edb0d7e429c9808ea92aaa156483185172add639e9338925125e3f84c73930b22d24c1c79f4edda62224842849397125e62e4908909b24ce249474b920f23fe0d2c49698d1324604dc1e282071dba392472692710d8a4fb4b3993192ce23c148de966c9dbb426c9cb892f24ce249490798b9242247fc9e29311124258cc77e97251dba3b6c7a898e931f53b769338925125a63443e18137078a081c33b90a726023aa489e8ded280a59b4831843929523b742b4948f0b22165c73e98e725464eac35f93cea25b19dc7248e4d0afa128c36293ed26323e048969800a72b484419d8207272a5d0a908d311124219dc284892b242253bc98889212e4a24ac33b8509304e514472e8e90a9df1b34490892b09561f6ca7791e11d424222908c88712553a5e2fb8e96a72f58c42319311124219dc284909b272e0f14211835f026e15fcb51943b05665f3c90885ef114e47e449298bb298a24a29cbd631040e118c211835f272e59c49bd94f129aa24a29cbd31131de2482be7c35f2f9e15fcb389146b15b4c44490909b0f8662b4495834b0cee1424b198efd026e15fc88f91f91cf217dcc5d9673272e52a2b5bd67b0afe5ada988d311125e118cb92835f0afe0acc497842320065a9cbe797e3124a59c4338985328ee4144c1f5311a1364c447229929040e3ffc18f92171bce10e4b4c91ff243e41fca2d80772ab9516e84d93111c8a64a47ff92171bce5a648ff843928b664849a58137040e5f8422d8461063e0f1405797c52e4a45d47689671034257141b09159006a4efc8349406afb307ac03b97d8a43f00dc083921eab8b10e410380af2d9e4ed4ae2943b260e4a34782879d0f624642bf0cfff242e4c44bf088cd1bcd5f8698899211ffe426c722992926964c0449487c3026e081c1d7903508b60c9c230831f078a02bcb198efd23fe5f8428786c50f7a146c723928f2ce256f4821906926b23c4a947c137015e426cb198efd251e5664884936f1b8a50acc339100afc3426c9888e451ffe47fcc90934b26023b6c09b83af206a116c1938461078a485c05796331dfa3f8490a959906f63844bf08e4f101e633cc7a95a6afc3537c8848dc52856619cbf055bd820e042c7bf91752cda56f421c807f07124a54b374fff924a426c90b88ed311217bca3b8ffe9c8b485c84d8e4532424c4484d96332f8a4bfc49497090a12146cb805709a42e4c4484d98d11bce5a6421c945b069a04dc10380af2c663bf4b848979037a032ca4e903f22ad5c26988909b242e63446f3969923fe10e4a2d834d040e02bc8ba97091b8e5272722c92511da2014c444e479c8e39148695921a42e4c44c9085e511a254cc4768de71249648609b83c5040e485c98880af213658cc77e97c52e4a648415a8ebf1016386c8ac9267260200d49df96a927d221fc0bf90690ad2171c2dc85b70ab24424ba897e321b65c4ca5491ff22e93afeb9297c5213602bc988921706360cb4c908137078a081c1918ebf23fe45141588de708724dbcc4281a1214e3c8401a98832cd205fa790c0af066a3c8401a921eb10b62148ba8f7f006e036a75fd217262223346f35921924a23b4c44884d124a17bc3389842a42f485c338857f32414c46be2892d06764c4423182ab25fd4c4684d93110bde23b475f9888a623249484d93112cfa61a284dd09b1cf61cdc45b967c9cf7426c49784632ce258b284dd09b015e58cc73d97c52966426c05796331cf61ebca7b8efd2f8a1cdc3a58743125a4c0c19d834d25fe118c230845b228e57c48b491090ce26434c16892502124c4484b94551efe47ccb7354b3925e118c1a694b3125a1cd498198410ce2485a84dc921213657c484d9725124219dcb198e7b0f5e53dc49784632c624a3c74b95db1e9a3b6c49694a326123c8c8648924a13758cc73d94f71dfa426c4978ecf0bd649b44924ecfac663bf473d909b125e58c423196712f8a3b3cb9296331dfa39ec84d892f124219dca7b8ed50afa128cc71892510fe3c42767cecf1e9a3b6c496833b29463fe403e91b7263a0b6ca59509b924219dc3d687af0f4653dc39b874b0e8617dc4968fe126320cec03e84a31e0a081c84d916d20fa45c47058329212e3b42b19d633125e438c9eb85f72de21e8c8598fb4ade358cc49793d70bca17bc49285f90bee59c487196f112564124496917d1b5a36d40f4813120e210e4ae49633125e4f5c2f2820722fa426c03f9049026259c42f7892503d241c421c97af1dc224b42fc90e3124219dc2849925210e1e6c3cc90b3277a45cc7f092a11d0e3a8c8f155c9ab9237ec494517da09224b4b19892f27ae17942f789250bf2))) (q (q (ReplayFast.packedGroup 6 0x58c421381a526da202c9c28e60a6db4db49d28922a833506442a529d86764a7449486c32ad25d043db4f27aede1b343e98f272d2a53e4496929d084e01f471856e98afe5dbcb18907f12425b1c10796e8ad8f0694b6358cb925221a4c65576faede58fc9cb89232ef624a2b1fd56512515dbead689232ef624a2c7bc923164a3d84c7b915b167248acbb7963eab5b24a4ad6892d1f6e5f3449495ad301a24b4bd8807d040e59eac06d80d12495f364949565125256b449697cd0afe610c10380791b5636c47cc9365124263bcb3d5843924a3ea43389842af9b5f3449695ad12515f36be68fb724dd5f3665b89292b5a24b464297cd006e30dc7db857f26a221fc7ee98b92e9a4d447e08b271ec21b0cb45886519e640ac64a857f16725024627892b175e5224b92911f2b82490cbef943112422acc33c866d2ee60d4c04798092c72641468195b131ca5e4c7f68f432cca42749c5972d25ba515c7688dcf02664e64c5e973b1f2250f2be6c9292b5a24b47db89292ef656b4496857f281224acbe6960d2b0a4d4443f98b91fba54fc88f95c1221261dc023813727ce5acc853940307664b5c83f560d8afe447c49052dd849e57cc96e960ca81324a4b888923281224b47db961b124a1b3409b98bd2b8245a42bf95b50cf219749a89615321e4e5c8e5987aa8131b34a0499232e22248c9889614ac373ea4c065923b2461b34b0d592392421f6cc91892d2aae4174c77807d2e22248c10393972592393483288471f6e59eca0e95591249419649087db2e22248c9cb86cd0f664b248329199203d4196490971112464e5cc91892d20ba01f410389210fb64194964901f32224f52c77d05531dd39367268e511ca643b2b99d3372e6537966f291e4ad6f5adcb1899169fcf3f9c9579682add35ba4a7a58afa37e62bc84956dfadbe3fea74bc9271d2e24ba7f5c35f1fd556a615295a9125d5ace21196b3125d407680e9350a1c346fc8705133a2665e4aa93d6312a4e24bac44d1bf31113e46b188f909f3f58c47cf5383967251149c14fe79fce48c4c578e0eafab62bcbea555faabe24ba7c9cf93125d3f7e7ef892ea13762bc84d57cfb15e5f3aa6fc92f0ce217bca3b8e4b29bd5c96b92892ea37f23b449752e5b15e4b929ead3d5125d4fae9f5892ea47b48f44975469b15e51a2b0ad615125d4abec5792ae9e1b3c344975565aaca24baaf9d5f3125d3f767ee892e9ffb62bc7fe5893b15e624a7dbcfb7125d4196832892eb087610c49750b5b15e42d2bbdd77b125d3deec578f7ab247648c4975713ae2624bab16d8af2c593d3e7a7892e9ddf3bbc4975691ad2224ba7c1cf83125d5a86b50892ea5934b24497586bb0d624bab67d6cf125d5c46b88892eacbf62bcb2f562bb15e58aab5cd6b9125d586eb0d892eab9b573449755adab5a24baa31d463125d5026a04892ea01b403449750eda1da24ba801d8af200547eec5791faa0b7416c4974fd79fae24ba803d007125d4b7e408892ea0b31d2c4974f0b901a24ba854c8c7125d598e464892ea33322c449755218e6e24bac5fc7f5125d3e96c578fa4b037204c4974fcb8bee24babead7d5125d644633b9910aabf5dec49451bd878a00dc8de96c304a24c02b51c9231c525a8a810cc992042557c7e5556d924600dcab658af925262bc402965b124d62bec578921124e606c49698bf0a1224a4a909408b037606cc578927124a24a449085ef0ce6617c28491992cc642a494e905b1e161b0c82c50a992460a94854941d315e2484c0d8925124e19cc2f790a92f624b7c46691bf274a248c91c9306a5bf1cdc493981b25be24928dfd81b124a249c2f798af124206ac0d49199325d38c671891beb15f62bcc0d9211124962be85497b11246249cc57926d30362494af2820731b24ad4a5197f9125962be93690a9315e0da41389327215249b449397612a7e24b2993d327124549b6854926d02c2248cbc08928a4db49b477c8927247224ac49682a512521ae46d491192bca62b492994c10e9a5c44c368e18a4db24a44958ef9125a1ae449392392152606c492926d2f620a9421397791df224b4152842723d95de6bbc904d25524174a608085269a0c1485c87b72e2a5e14a1d94cf07f24d3ca508922a69f1ae43db934f286a1be437a92f92bd14136493892b21525c448265779a1525ec477c892d00fa5794bc08923040e528cbbc9120af03249cb88892ab15b09044964ef99256249cc0d892524da1b3477c8928a15342a449352b588460d7c95a892302ca5a1ac2fd633272e617a854c57f3036249433885ef3085484649385ef0ce248e49834de5a8a637927c9c6791f255d068059740a0675ec421181a506be081c1e2914d026e3aecc5056879246081cb43581bacce249c1af98af303624b491c95ad12515c9649385ef31a319c48a358bfa4da599c492526da72e249cb19909b124617bc3389306a137426c497892708c64e5cb19892324da58b449286713161426e159892ead6f58c482a5633924e53b49cb89231f8224a29cbc92712524e5c4978805262224842849397125e3a5cb1996b7125a426c27198bea1374e5c497909b2d6e24b4b7998d10f86499c492972526222484819850924223a5c19780b50166081c33b963321520f1409b98ad0afe01fc03b978130de433473c8e8320be44b4c8a8fe12866) (ReplayFast.packedGroup 6 0x248c2b494ff2a124184aad522b924e48ec1af82071246108c496856924564c8c39a96e9124948ae915892cadd35424b7494fea457599c1038929124644a44934f199e324b92a3fd47f20fd3d7e5928f5f124648acb9991352c2e456cb94573396e25ccab33d23b2cce249c23189250ce20d7cb15985ea6fb24941af962b26fa400aa4cc3c521ea04b4a4c555b90d253b4aad54df924e24ac494856929be24ac49494cd0f86249c2b4909b1bd9537e493952130d6537a6f6cf310e6a36e284dd09b24755f4e03b97d29d5f2ebc7575591826e081cac88deca47724a4361923b1242614c9009564a47748ec4958feb015e0d3c4949565124e48ec49598532a4e2494b2d86c3240251fc8554febaaca249ca93892530c624a47f5947330c63dccb2d523b924e4f34a939853167248ecab28b85124a21fcc31857f2f1a33cc8fd925d1cce58c4c1597c90d9a43dc6818c9515662dc4c2d94892922412c0d2901d21d24cdcb2f950d30c2320c5508c39247e5544a22929d175e46ccb0790fd28d147ee2bf95652a4e249443f86cd30b60694211844523f5614eab29527124a5ec40d298531256249c2bf892927f23f8c7d886bb124641bc211956cb0a7614c493556daada3eccc505853aa4e2494c4f98532a4e2494ab281a51016108cac1844523f5560ea9389252aca108c40388092b06202cc3193232eee24a2c29d65b125142aea7690aaad1b1424bb75565924e55944945527b0c6549cb468926aa4f549c49396711252614ca3b90512cb5549e211892910fe618ca9386c31f5a248c103813729c6249c2bf93812df638a47008ed0b0ab3804c2a4e29adf638a4aee538190fe19c42bf855727024ce44918137006e38940ce818d0b754e062bf950929fe143c9c05201924e19dc2bf98630a121f0c90091472ce2108c7f598931f4a5f8c7a398b6a047408caf1924cadd317aca6950aba1565ba2728c92d325e618a7d8c57f1f61392649181612d0d3f8e43e8fe29c9f24ac7278e491ca23d644944f9f9246081c95a9893056e446a8c3d631230e24b449392df1f3d461eb188927230e5ae42bf976f25be6224a7e946326624382b5cd631124e5ae496f8f9ead735ae4679892b1252449c6268baf2f622a84a4492352486491c59c90e92ee62e14492918729021ae4b18892720aa3f9c64298631be24e5c7a7892115664f34bda95d7316a40ac7f68fd72f263d0cada991d2726340cb3293eb164e42b4b96924f24b2595cba6949124f156d67f39863124e58c482a892b12521ae49cb857f25be56d4ad9901f22f6581443290a920d61eec3e090069faf3f9cc31892b125258c49cb8fd70f8a3bbab5cc92b125258c4b5c8926a30f58c4493850f2edd520649589272c6224a4a409631124e41548df857f2ede4b7cc4494fd230e4cc4a315481ad7233cc19d8cb7125658c449394811252449c6268baf2f622ce455093f7186e4904923948921d25dcc9258c952c723f9c9549797156624849e68b852f6a575c9cc96c522663d0c9ae89252ede4fac96f945f164e46ec7cf97832e5a48ccb2b8fab244a52449029879086a46d47cc911b26024d941b19686a663181c998548192520ceca404df1a72e32da856c92b1252449c626973b186e4e62bc1cc852f0549e693c90aca47b249c82a8929272e1ae491e4eef924e15fc49486bb25be56cc82a95b51dde249c82a89291be23f5c3e08fc89fcf58c47f35225a44a49e44924fe7924624a49f5892aa0573214496902b2499496692c97892d723f9c67993a29d5f24945c28eaea9034aa47eb5795a66e4a72b99cb2512463d7c9159732b0c724a4c3193391245618e493892d30c658c41039795006e01f4a4084270afe4e94b1a967131a22492bcad863125a58c421397952c6a2492bcac92730c624b4b1897951c0e109c91494a324424d7abcace0730c624b403e89290d865e54a0c8f99236e530474f965aa83300d4c31892d125215fc284892100fa081ca2f80e11efe109c3619418af2b00d47039863125a109c103807d12521b0c2bf979528be1424070892128323dfabcac57f1daa36e2a0cc137048a21fcaee4e07925a24a4c31963100fa109c1038e070afe109c361887f2831618ec31892d00fa081cbca8927026e3edcad6833b325655341229403124e4b7cad55403924a429ca01907f0afe4a24a2f80af223e248296fd2df303663faad5d5ad124e499c3d7976eab5b249c49495ad2b56249cad6945f125a01f41038509124250e4286850f232a3c3421a81372f2a618c76d905931122494853940320fe5a0472055abab565a42786cf0d12515e5649489272ede3b5428691952cb5402e80587db2f29618e494892730c60a844965863ab5a143428791952cb563fea69976ea5134a24c7f9862a1ef42acb74976f2c6215fc87b96c6a15742ac6da976f1c625dbc7fa892906be51ccb3397769c6324b42138e311e4e11149639229054a476a718c92d00fa109c155833b1c613fd6855857f0d9a5dbcbc68ff520de24a47d9c423110e616c7d996a3283142ae85586c312514a765d79616a15724a4855929d125a5dbc0d291a90e76111421190b4a3535dbc0d29777272e248c2ba886923523dea855d76f10fe24a48559075084638a42bf96faa53b24ac6da976f084e01f494e936d1c52593a9b6c9292ede3ff42bf86c32ede)) (q (ReplayFast.packedGroup 6 0x458c91d987512565d84496968d12420d4c1ea805131f2041cbfa98732ede47bca2f850f2bd609dc9f158759252458c96f9874a2c7458cc5c8928a2c75ec4491820728ea1424490945f22c624b4afa807d247605848df92cb078a04dc21a93a52d7606f48d196713152063c9c68f7f238e376c9f0950aa2c751d4286850f22c559c691d92d72d425c4aa02c077280a5644b3896b2b233429cc8c807122563b329d7cecd2c224eba93fd27f2506493ab33d6672abd5a36b33968ca0b7599c82d576facce5dbaa3ad6672edd48aeb33955eb0d7599cc354f93acce3e4a91ed66724794b7eb3392dea5bb599c96e5711acce5c42bbdd6672ef53f7eb338fde9d3b599c74e4e97acce3a5a8dfd667237d493eb33924eabe7599caf94e4bacce392ab79d6672de5458eb339162a3df599c8f74fb7acce3edab89d6672e255a26b339688aa87599caa15267acce499aa9ad6672a693e0eb338f82ad43599cb5055e7acce579ac34d66730d15b3eb3396ceab9b599cae655ebacce57ac49754d7acce535c497500dacce4032a5ad667296a24bac8ed667323942feb3390bea447599c9114f0bacce3c2ac89d6673225598eb3396629f53599c7d45521acce5482c5fd667317d3f2eb338fcaaf2b2dc44928b8520965e52b33c929124e62e4b3356318f8624a2b33d6672c62108c91594751246488491d835f256a59dc728911b124e38544948e110f863e7c5598ab10a12635c7e8892b1c2619dc1a997cf2ce20fcc98595ed2d0d3e7eb1894751246488491d835f124e3e7c4928e132ce244747099671124e50ec2bf9214a87748ecb33963128ea248c910835f1f3e2494493867124564ad472889290f8659dca1d914d325e04dc2119671315e1cb472c892b0aae0d4c80c91bd2cea06f403f8fdb0ede4762c57d8af07e648ec22b845d28ea248cb18922124564ad488d835f2cee3e7c492967128ee55ec9e68e111db63854493914d192a480ca0f8db919e6599c65b963128ea248c910922b24764ad47288b271ec22dc492b8f69175e0d7c61b92411eaa4dfcbb99551325e320c8d990231fda3e7c49289271c9219c459c8b8322363b6c8a681370a1a2a84913930321fa5fbc7a183b92d864d54b6a900f1e3136e62bf8db8a23b24842bf911c9c2748ecb189475124648841af8f9f124a249c724867124564ad488d96771c260f14b25914d026e108cb1697d330aa5a1c01b961f0aae40d41d391a7218237547928ec4b15f58c4a3a8923244248ac91d92b506be446cb3b8e491f3e2494b389477124e19c46d18edb1c2a62bc2bf8db90aae21fc9be94ed2e69392691d96672c6251d4491922106be3e7c492922b256a394449487c32cee446c7088e131c2a50ec493964b026e108c7248edf00ee06f46f48ddb2e8a2484b978e590d720bd417c961d2fc642e47c494ed206d5d16b339631084648eca3a835f1c92248c09b922b00ee06f46ed8de9229a592cba2985524424ad472889290f8659dc88d8e111c263854493850931ae3f4417a892b07e64d5aa3ac927125251d44969667084648ec1af968f264644a2b47d47512525a3c4959667125a1f0c43e8e4f31aa5524828880925f2397ca1a9636ad1f2e0c492968f192a2a8491a96672c622dc492b8f69186e48ec5d79241321651d449689290f86320c6798cb72ec22ce4a44915b0ad219c49bf97732aa246cc8118fed320e2c94b1e9475125a2494338892927da58eab1ec921156658f49e690fd2fde3d0cc5888691ebe1cd46f993552ab636e483b8ea725ca4e84b5f5907924a19c491d892928ea24b4c8385690f861b0caad98cb22d55a3e4949475125a1cb47afd475125a599c894590bb21624a4a3a892d2cce58c42118b711ebe5a3c7af990b221648ecb188b7120665224757568f924e48ec1af93232d1e24acbb098f70cee4fb4b1d4f5fb21624948858b83124a642ca3a892d124e48ec2848baf1ebe2ce4bb094dea217249c4949475125a1f0c91d85090ce6641cb1d910b0ae6167c9a0590b92422acc9e6923b124e642c4959475125a5d84b188baf15424e0ac85d23b06be24849e68ab3245658c42118baf32162a849c19415229a592c1e281371d766152c85cbaf2c622dc40d28b833216585c99b8aa121e1642e1af89290d7251d449687c308462e64c859371036243647c49052a8eb599c03e94751ffa249cc31892b12521f0c2ba887d31aa526c7278f31221a4142a3ad22b2c6206a4a3a4ffd924e618c91d8ffd124a19c495f8ed512525654b33923b1ffa2494494950f0e6a44a2acad3070d86556ab1dd6672c76565295fd863124e599c91d8929257e19dc9f695951ffa58ec49252bfa4764afcaf28920b0c7249cc3189290d86556ac58c6c31251618ec3181a5124a19c4c585863ac62108cc3182a5245601f485a97d528a6577c49483b907520edc36191c12c620a9449488690d86618c1af965f124a108c8f6922b00fa514caef943b04824aa488591911e0a589cc6990511f81589eb138920a383599c494986306be108c8e0948b24520b7c16d87b723aa37243ed89212bca533cbfd52a9b0c658c4bea83b70752108c85a922b28a624a495491112ae6379416f82db299e3724490887d288e634ca65522b840e48ac491820f2efd6356a7698d4afdf5fbc85e892ca45748ec1af922b2cbe24941038929124e) (q (ReplayFast.packedGroup 5 0x5f8c03892c728ea1424a6989211db23e0c2a989290f86471435c97a322363fcc2cc8fd8a237446c71e8e111c2a0bc27e5d77b237e5a34a90923b272e3f2cbaf8928a4cf46fcbbd923b272e5a34a90892524ce392c785975f125146feb5b977b026e081c91d83c52d1a54848df892b24765dec1e293972d6e5a34a9092df24563b6c1b089290f865734c3496bd2bce42fcb6795912fc6384470a807f28f20bc4a5a8efd255624828dfc925237e3ea433892671d3a392c87596b310163c2ca698f9525ae4c2c98393b4a45748acc7c8b392d6e2dc481d8f072d1a548496f9267301e412c5c28e971566463499b9861247e641449093cd2ef6501491d8d9f32323c3cb1890a7026e62f46418d03189e081c1e28df1164e5e54a0090231d9a3b641b181651cde535c4948c3720c61434a69905f175e4e64b718aa12dfa5cecb6f8c951caa4084b2c8f432f12568477d927e9d9b5a34b5b952125be3a5cbbd8137317a248491d892b1b3e58c48538207272e3b34a6780713146022489e84392d6652a4a9a97e306a651fc12782f3061a410449486932b993a5eb5b977b280a48ecb468d9f2c62429c96f93970a123a5cb3394d71d9a3b5c8068928a9af5dec09b820724760f149cb968d2a420d8c0b28e6f1252418ca6b905b2b9a5af496b4d9f9b3e36846d1966722355dee9158922ad6f5adcb46d68d2ef624a2b46d68d125a248c7db8207124210d403e923b2a7e461c9d29635124a46fca2f91ed124610d4b1a8925237e3edc103807d31e243aa8f6d1ed28726474ad48e512e265b828f6c92d086a248ca9f91872c6a47b4a2fd45f28e9394649682a72b523942a9fc92d124648ecb4689212a7e5614afa93af124a3f7cb08968d125a248cafa93af1f6e2494a3b8ed924464b7c9335611ac22533c8f653af924248ec491958506a654fc7db8137040e10d403e9591214e4ebc04791f5247a07241b1907f25ba62fca4c55f5ad1a248491d89232b0a0d4c496953f026e081c21a807d2bea564485393af03924cd46d2836302ca07ac8de8ed12d0e57ccb4455f5a47624b4b4689211246081cac28fb7086a24948df8fdf28ea517cafa91ed054e5844ad491592dc35264b7090f4a3db081cb468921125a57d449291bf1f6e10d48f68ed126e607fc87558f9b1f2249449496332f6224b4a9087c32d1a2484c4f8219011e24acae88f3130d6402c287850d2b9a644cc7681852ea15ec6c7c89252f6224acb46989eaf635ec4c7c892500fa10d4ac889232e2224a2a6bd5430f86535ab19d23b2c6651d2c7cd8f930ea24ac8b1923b2ec224b47ef84352d1a24841a9976f23de517cb509870b1f3) (ReplayFast.packedGroup 1 0x249cb4691bf2a4261ac4945521ad1a548496f96f324ce46fcc7c8f93111a48ecbbd93972d6e3f2caa198692d7a579c85f96632b22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088008000000000080001000000000000060008010000420000020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088008000000000080001000000000000060008010000420000020000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088008000000000080001000000000000060008010000420000020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 53, 58, 76, 87, 101, 102, 156, 175, 219, 231, 235, 250] 0x400088008000000000080001000000000000060008010000420000020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)

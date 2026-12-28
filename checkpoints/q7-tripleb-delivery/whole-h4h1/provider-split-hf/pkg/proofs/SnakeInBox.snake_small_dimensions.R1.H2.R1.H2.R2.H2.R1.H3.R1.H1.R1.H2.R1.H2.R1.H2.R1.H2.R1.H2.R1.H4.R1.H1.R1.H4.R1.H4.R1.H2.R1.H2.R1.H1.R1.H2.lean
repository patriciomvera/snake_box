import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xda1ac3184b) (leaf 0x12b826))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x6704e)) (.fork (leaf 0x1c22844e891) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb8569236)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1d439835) (leaf 0x10960b414))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1b23542c855)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b22e44c889) (leaf 0x141852))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x124898)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1aa3144a855)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622a453889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x13e84c))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xc8589310)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021f43a86d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x148689288))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe35bf24e)) (leaf 0x1ba344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233448851)) (.fork (leaf 0x10216d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x15222414809)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1d239c54869)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17a2844e895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdd5b3364)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1be35c69857)) (.fork (leaf 0xf61cc31833) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x122894)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15226444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ee3cc738e3)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe7dc838e)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c48851)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c62cc51883) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15e27c4788b) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbd5732e4)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b23544c859)) (.fork (leaf 0xf21dc2b837) (leaf 0x10c611266))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2023fc4087f)) (.fork (leaf 0x15e29c4782f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17627c4d88b) (leaf 0x142854))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xdb5af24a)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf61d439863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xde19c17827)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13a2644a893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x121812)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e639c718c3)) (.fork (leaf 0x14622c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1458da))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe5dc4250)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 15 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x14224447889) (leaf 0x12de54278))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc4d82302)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17a2744a81d) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe05b9370)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x105e04406))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x123896)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de3a473867)) (.fork (leaf 0x13a2444688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb4561234)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x5)) (.fork (leaf 0x1822844f899) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x12a824)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61bc35863) (leaf 0xf15db256))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2102202402803004)) (.fork (leaf 0x16629451883) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e2444788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xba56d236)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1d42a835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xf61cc35863)) (.fork (leaf 0x1de2fc588af) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x2023c4778b1)) (.fork (leaf 0x1762744d893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xd95ab248)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021c436851) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22c454889) (leaf 0x1646c1298)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1a625c49883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xca58d240)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e63ac738e3)) (.fork (leaf 0x2022043f841) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1de39c678c7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17e2844f88f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe45c124e)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae35469853)) (.fork (leaf 0xe21bc2782f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de3ac718cb)) (.fork (leaf 0x10d18f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x106a0b) (leaf 0x110619268))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1da394568a5)) (.fork (leaf 0x1622bc56831) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2f45089d) (leaf 0x144681286))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdf5b736c)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1e61cc31853) (leaf 0x131832))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbe15c27847)) (.fork (leaf 0x1d62bc5588b) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e27c4c897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd1d9c336)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13623445883) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb255d2b8)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4e891) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe9dcc252)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 16 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c234466891)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x14620c11803)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xbf57723a)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ba3546689d)) (.fork (leaf 0xee1cc33837) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb212423809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e638c698b3)) (.fork (leaf 0x13a26c4a81d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdc5b1360)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b235c63857)) (.fork (leaf 0xf61dc39863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xce595242)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x18628c41803) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1d239c728e3)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xe6dc638a)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1111d3)) (.fork (leaf 0x1de1bc3582f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a224446889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xc6d8623e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13583a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1de3ac578ab)) (.fork (leaf 0x10e1b1) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12789e)) (leaf 0x1d63346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10760740c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1da2f4588ad) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22644b889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd5da4246)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x19a2b44688b) (leaf 0x139842))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb6565234)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x4f01e)) (.fork (leaf 0x1822844e899) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xeddd4254)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 17 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x72064)) (.fork (leaf 0x14e29451883) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2744680d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb956b236)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1ea1d439835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x114a27)) (.fork (leaf 0x13e2744d88b) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd85a9248)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c437851) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622a452889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a625449883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x120890)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4d897) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe3dc024e)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21bc3582f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d239454869)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13c848))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822c4578ad) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17a2844e88d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdedb624c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1e61ec39853) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13e2644b893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd159b244)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1922a444809) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xb155b2b4)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1298a2)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 9 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ec3584b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x11620c05803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e23c4580f) (leaf 0x126e46274))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x11d80a)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1dc39837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17a2744d895) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdbdb035e)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e61d439863) (leaf 0x1308b0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a2744a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xcd593242)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14624c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe65c5388)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 15 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e635c69853)) (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a224447889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x11f88e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1ec3986b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1622b448831) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe0dba372)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2b4558a5) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13225c4a889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd4da2246)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19a2444688b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb5563234)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7)) (.fork (leaf 0x1822844f891) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xecdd2254)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1a233c66851)) (.fork (leaf 0x1d61ec35863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2402803004003004)) (.fork (leaf 0x15629c51883) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19e27c4888f) (leaf 0x125643274))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbc5712e0)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1f23646a899)) (.fork (leaf 0xf21dc39857) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023e440879)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1762744d81b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x12581a)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xf61dc3a873) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x15a29416825)) (.fork (leaf 0x15e2b4558a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1a62cc49883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xcb58f240)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1d639c718a3)) (.fork (leaf 0x20220438841) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1a233c668cb)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e2844f81f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x128820)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac3384f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xde13c1780f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de3ac658ab)) (.fork (leaf 0x11318f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc3d802fe)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021e434859) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1622bc48831) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2744a88d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdfdb836e)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x105603262))) (.fork (.fork (leaf 0xa611421803) (leaf 0xee19c2b847)) (.fork (leaf 0x1d62ec558a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16e27c4b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd2d9e33a)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19626c45883) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb355f2bc)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x2023fc778bf)) (.fork (leaf 0x1c22844f89d) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0xeadce252)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b43582d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x12222408809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19e27c4780f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xc05792f0)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e638c59873)) (.fork (leaf 0x1ba2744d81d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdcdb2362)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee3646b857)) (.fork (leaf 0x1e61dc39863) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x720dc1a833)) (.fork (leaf 0x1d62b45588b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16a2744c895) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xcf597242)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15224444809) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3cc728e3)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe75c738c)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 8 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1131a7) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a228448889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xc758730c)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ce394718a3)) (.fork (leaf 0x102a03) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe24e)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21d439835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b22644a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd65a5348)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1de39c53867)) (.fork (leaf 0x19a2744888d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11b806)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x5702e)) (.fork (leaf 0x1422744c821) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xee5d53a8)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61b435863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x6a054)) (.fork (leaf 0x14227448821) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15a2744680d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb8d6a236)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1cc2a835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1de39c5786f)) (.fork (leaf 0x13e2744d893) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd7da8248)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3544a855)) (.fork (leaf 0x1de1bc2782f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d22a453889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16625449883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x120810)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x114621440))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ba354668c5)) (.fork (leaf 0x1762d459893) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe35bf37c)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1d239464869)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1c237c6b89f)) (.fork (leaf 0xee19c2b837) (leaf 0x134838))) (.fork (.fork (leaf 0xb214424809) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622bc568a9) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2844e895) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12681c)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61ec39863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1722d41c835)) (.fork (leaf 0x1762bc5588b) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd0d9a244)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19226444809) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xb0d5a2b2)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023e47a8e9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x129822)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239c728c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbdd742e6)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1de2fc5788f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1422744d895) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xdbdb024a)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c69857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x130830))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xee19c1b827)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x121892)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1e639c718a3)) (.fork (leaf 0x18622c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1b235c6a8d3)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe65c5250)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xea1541a815)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1d638c658ab)) (.fork (leaf 0x16224447889) (leaf 0x13d84a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x11f80e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023846c8a1)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622b454831) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17a2744681d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe0dba24c)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x106605262))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2c4568ab) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd45a1246)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15a2444688b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb4d62234)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x85)) (.fork (leaf 0x1c22844f899) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12a8a4)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x610a212422843084)) (.fork (leaf 0x1c629451883) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15e27c4888f) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xbbd702de)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b235464859)) (.fork (leaf 0x1ea1d42a835) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023c440871)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762744d88b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xd9dac248)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7a0d416825)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a626c49883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xcad8e240)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1d639c718c3)) (.fork (leaf 0x2022043c871) (leaf 0x115623444))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1e62d459893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe45c1380)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x11218f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc357f2fc)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021e43a859) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622bc54831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2844e81d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdfdb824c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1be35c63857)) (.fork (leaf 0x1e61cc31833) (leaf 0x1318b2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xde19c27847)) (.fork (leaf 0x1d62bc5582b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x140850))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd259d338)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239c718c7)) (.fork (leaf 0x15623c45883) (leaf 0x138840))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb2d5e2ba)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844f89d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xea5cd252)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 16 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c234466851)) (.fork (leaf 0xe21b43582d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x18620c21803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15e27c4780f) (leaf 0x128649276))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xbfd782ee)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba3546685d)) (.fork (leaf 0xee1cc2b837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e638c69873)) (.fork (leaf 0x13a26c4681d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdcdb224a)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61dc39833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762b45582b) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1aa25449815) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xced96242)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x13224444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da3ac728e3)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe75c7250)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xee15c1b817)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16228448889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xc758723e)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce394718c3)) (.fork (leaf 0xf61cc3585b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x144858))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe25bd24e)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23646b859)) (.fork (leaf 0xf21d439855) (leaf 0x1328b4))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xbe16c2b853)) (.fork (leaf 0x17a2b45282d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd5da4346)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ee3bc73867)) (.fork (leaf 0x15a2744888d) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb6d66234)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x5602c)) (.fork (leaf 0x1c22844e899) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee5d5254)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61b43584b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x79072)) (.fork (leaf 0x15629451883) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2b44680d) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb9d6c236)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c23646a899)) (.fork (leaf 0xf21d42a835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2c4578a7) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x2023c4778d1)) (.fork (leaf 0x17627c4e89b) (leaf 0x13de74282))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xd8daa248)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021c436869) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1422741081d)) (.fork (leaf 0x1d22a452889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16625c49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xc9d8c240)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762d459833) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e2844f897) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe3dc037e)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ae35469893)) (.fork (leaf 0xe21bc3384f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2b452825) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1de3b47586b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc2d7e23c)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdf5b724c)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee35c69857)) (.fork (leaf 0x1e61ec39833) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x20230440841)) (.fork (leaf 0x1762bc5582b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2644b893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd1d9c244)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11e23445883) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xb1d5c2b6)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4e899) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe95cb252)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a233464851)) (.fork (leaf 0x1d61ec3582b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x12620c09803)) (.fork (leaf 0x16a2a4528a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d239c72869)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13b846))) (.fork (.fork (leaf 0xb215422815) (leaf 0x11d88a)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xee1cc33857) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3345688d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ba2744d895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdc5b124a)) (leaf 0x1111c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61d439853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762b45588b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1aa2744a893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xcdd94242)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e63ac718a3)) (.fork (leaf 0x18624c41803) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4781f) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe6dc6250)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3a43c86d0d61a834c61052)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d638c5586b)) (.fork (leaf 0x14224446889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xc658523e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x146685286))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12781e)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x107607262))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd55a3246)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2744688b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb5d64234)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x87)) (.fork (leaf 0x1c22844f891) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xed5d3254)) (leaf 0x1de33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 105 [106, 107, 109, 97, 121, 41] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233c64851)) (.fork (leaf 0xd618c2582b) (leaf 0x12c828))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x640a813024043084)) (.fork (leaf 0x1c62ac51883) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x125643484))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xbcd722e2)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23646a859)) (.fork (leaf 0xf21dc39837) (leaf 0x1338b6))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x17627c4d893) (leaf 0x13f677282))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x12589a)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61dc3a873) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762bc568ab) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xcbd9031e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d639c71863)) (.fork (leaf 0x12622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1762dc59893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1288a0)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e635469853)) (.fork (leaf 0xde1ac3382f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x12223c46889) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc4581300)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023846e8d9)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e22c457831) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2f44e895) (leaf 0x145683286))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe05b924c)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc611421803) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x123816)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11a804)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e821) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x101163) (leaf 0xeb5cf252)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e234466851)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d239c64869)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba15422815) (leaf 0xc0d7a2f2)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1dc33837) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1e634c59873)) (.fork (leaf 0x1422744a88d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdd5b324a)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e61dc39833) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762bc558a3) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x122814)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19224444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1de3ac738e3)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x112a23)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe7dc8250)) (leaf 0x1a233c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea35469895)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12f82e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xba16c0e81b)) (.fork (leaf 0x15229c52889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a22c448889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xc7d8830e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021f43d86d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x147e88288))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0xe2dbe37a)) (leaf 0x1a2334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d439855) (leaf 0x10960b264))) (.fork (.fork (leaf 0xae12423843) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de39c678af)) (.fork (leaf 0x1b22844c889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x124818)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ee39c63867)) (.fork (leaf 0x19a2b44888d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb7d68236)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x5d03a)) (.fork (leaf 0x1822844e891) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xf61b435863) (leaf 0xeedd63aa)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27fa1bfc9ff0e6e0dfa1f9c831039d06ce0d989fc87e3201c4048a1287df16e455185b687db22841cc4187828a0d040e981870fa10f6644c88a114060bac1cb43d7833a074a1eac7fb159a1fe21e7c8991142280c1e6c2df07390e4e3c089b911bd0e363688a068717081c25743858c4e28121b9c9fb0e6e19641b9438388e2281a1bfc27b0732161c45085b886f71eb43ba87d286e727ec28089550cfd0dae4fe8159085e06a21a6c9fd0c661a6a1a5c36306be07421a3c97f130206b60d689fc868b1ff456488008687234446981ce8683202c40281d2867b2754503433b89fe202c3eb433987ba0cd624c846c860b21cc19a430386060c140e6433590ee074a191c63311a6184a190c10f0222074218fca630de50c7624d846c86370bfc17e81cc85e70bb417481cc85e30bcc17881cc86333b04768427384e6341218bc2731a050b9e1398d0085bb09cc67f42db84e633f210cc21918350b5e10c8c1885a7086460b42cb84323052164c219182508861108c0c858f088460542c584423022161c221180d0b061108c04845308a45f742bd84522fb215dc22917d50ae61148be8856308a45f342a780162f7a152c26b17110a8e1358b86854309ac5c2429f84d62e0a14ec22516cd091e1238b568537091c5aa424984922d22137c249168d087659c826f043a2caa14cc26f164d0a5e4ea82958f222402149c9f901420f2c080428d905e0ef41ca428585f2073213ec77d12261eaa13dc10513f109d668b8d190f2509ce67c800119f509b640c881d142506a60d489fc805727e4080802b020d095646a88d7039d090e5af8b61011f158c0478a0284532f8c0ec8be484433004601815b8c72056c4fe421b97e229345f94219981e07c460842138b1a27fa078cbcf179a291c5d140ef976e03bc5dc400b80162f245db8bb9041a002c12c826b179203c45bc8b891736002c1358225179203c45e58baf17622e8c5cb8b8704e62dda106cb8d148a2e3a078cbb9176e2dbc51c8b70801709d4078826b171609645be825516da091c5ae82190426086c1108229041a002c7678ecd15d9002e0058afa841b0834584422984522c4a110c2211641086e10d8b308427084c5a0421984862d3a078c26b04b208941238249173e2e845c68b8f17122de45bd8b6f16e22da45ab8b4901e2087410c8b2916562c9458c80e7162d03c659c8b33166a03c4136427584d609641128bb3176a2e8c1388b9b17122dec139cb6716be28c45b0427197462e345208b8e84df09bc58a81d5162d09be10c8b1884db173c4fc426b96fe076c5c04259844a09545b5422584b209ac112821d04322cec59e8b3516522cac5928b1901ba2c5a135c249169509661238b5884ab09541248243169909561238b5a84932d0c0018b44848f2d440eb8b528487084c1128b3e8427086c1098b2e8437088410d8b1e844308a41108b10845308a41218ecd1d962baa121c00b15f108a61068b06844b084c10e8b2c8427086c1098b1c8437088410d8b0e844308841128ecb1d922ba2112c00b15ed08861068b04843b084c10c8b1a8427086c1098b0c8437086c10e8ec91d8e2b9a10ec00b15e9086e1068b028433084c585821904363b147618ae28437002c5784219841a2bfa109c21304323b1c7628ae48433002c5794213960208364fa8afc801727c4577400980122a44005420980122a3c005420780122a34005420180122a2c00541f380122a1400540078012299c0054005800a288c00341f1800a288400341db800a287c0034003800a287400340018002286c00141d98002286400141d78002285c00141d58002285400141d393ee27cc50741d193ea27c450641cf93e627dc50541cd93e227d450441c993ca002a0e2c9e10015069e459800a834722c4005419d8f52001a0c6c7a7000d062e3d2800683131e8c00341878f42001a0c2c79f000d060e3b6800282db1d9c001416b8c92001a0b4c647000d059e322800682cb190c00341638c82001a0b0c63f000d057e307800282bb182400141478c0e000a0a2c57f000d04d62be8006826715ec00341318af2001a097c577000d04b62ba80068257152c00141298a92000a093c5450005049629f8006824714f4003411f8a72001a08bc537000d043629a800681f714cc00340f98a62001a07bc52f000d03d6276800281d313ac00140e789d2000a06ec4e70005035e00384e30009034e00384e10009033600384df000902e600384dd000902de00384db000902d600184d9000102ce00184d7000102c600184d5000102be00184d3000102b600184d1000102ae00184cf000102a62628008814f0f5400440a5854e0012048c2a3000901e6150800480ef0a7c0024075853a0012039c299000901c614a800480df09b4000406d84d60002035c165000901a60b1800480cf0584002406582620002031c12f00010186093800080bf02dc002405d816a001202dc0a900090166053800480af01dc000404580e60002019c071000100c60328004805f018c002402d80be0012015c05d000900a60158000804f00a40004025804e0002011c025000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xf74236433f93f61cdc228837b0ef6157c2ab83f6830f07540128023004e00c4017803901fa0e244fd8465067e00c401c8027005e00dc012802300760754001802901fa0e244ff844d079e061c21b840b0359061e4fd89ff04fa17b42f581330b0e1cdc4fe87230db211243d680a1087e12e40c388ab15360fd410f81af083e10bc212843906861e343ff834102c2259422a844687eb1eb44fe89fb036606b422b836b02b610e41a1878d120e1ffc480834107d62594256418793f627fc39b85870e4611243d6843f0db209f42f685eb0266028c4fe85d9030e087c0d7841f085e109421c83430f1a200c1a0843b12ca115415f418793fa27ec0d981ad08ae061c1b5815b087225941fa444d81fa00e44fd803b006e00a4012844c88cb0fe44aa87af04aa27fa0e4c8eb134e07243254161895a0584483445587d611160b2890a887705841fa443192aa232425b43f7839e074c3298166867f00e44fd8955004a008c014803b005e03f41c483ed0f5e1f5421d833f06820d244ff433f8abe0cfc50142bf84fa17b42f584c9057d0fd62288455097e12f425681d2871327e451a8104867f0b7c1ca40fd8072119407e842113f503f601c89fb12aa03f2103c2071d490cce1038ea2857f111c269418793fe27f40d981ad06d6056c21c844481fb11940c3803913f600c4013802307ea11940c38431057e00e44fd8037006200ec01380230006075407e843706660cfc1c483f687eb281c25d89ff0e6e161c32c8721086e06b43d7897b07e90e264fe8437036606b4528815b115a27ec22b843913fe1cdc3a5875907122a7c44a88a1113e280c196832b140a22e44de87850956239a1c4c45104fa12fc09985c903a60f540b3878d0ca6073c2ab8a030712130419644ab9222243c50944378eb627fa07ec465115a10c407e80a30076075425a84d113fe161c39184ab08910fae4e889cd1425061e0c3846507d61d4c4ff43eb830e119405180fd09610efe23b8a5f08d9085610a85de865306240c687d084fb1cdc2c385ba842b2a642f04187877e0094014833f095200e44fd803b12aa11440ea80030046009c01d803100720afc2328431067e061c13e89fb12aa1ebc10a825513fd09f650389fb12aa0ccc13e832903a627fc1a4c9fb0e6e132a194c55f1406120c2608328842b06b44bd88c91289061e19f8349030e281c10a83dd08da297c23b421580060afc199833f030e00ec0148025095200e44fd895508a209f42188349098a074c23280fd014608541f589fe842b000c15f8333067e061c01d8023005200942548027007227ec4aa845104fa10c41a484c503a600c40ea81b3068e08544ff43eb93f61cdc3ad8161095a10dc22a83eb120e1fac3f187d4842b056c50389fb0e6e12b40b3865307d6241c3c681cf0aae280c241821508e50fae50383eb08da297c23b44c5940e157c5018483098909f63be8a04830f00e44fd8955099a008c0148025006e10c42328039006200ec01389ff067e12a44fe80fd014627ec39b85870eb616ec21b8187085e087c0d74187867e12a422a89fb0e6e27f40c38161095a12f410f827c89a71cdc2c384c90b7604cc2f585ed03a6284c3c389cd1236242a268c5950b42177a267c3410f5e1f5213ec439035d061e25484550266000c00e834103a6061c13e8a04899b008c01489fd067e00c401c8027006e009401d8465086206cc0d6842f087227fc25489fb0e6e161c2dd813312aa27ec39b815b0952000c22884bf03a6132e32c8166899327443ac89ee888f13245098447123a2422264c4bd120224744e88a12898b0ca4260c7851409059e4fd868102ce19fa256c4ad13f512fe3c38189097b240c5708906896f19644a144b58b2e168c2ef42558e6e161c3ad8659127a1ca436c825482c305844fd443188ca00e44fd8421086112c64568519086d12be2c1854e8863119401c89fb006e00c401d8027004625544ff87370b0e10c432c83730b8206b4340872107720efc2f381670b920d043d7897b0ff912b60b581690cf912ae2288777140912a64508396891710a4450839688cb28dc4fc4463890611860f0847288bf1b04309445b890611ca22cc1d306821eb43b987d688af27f421a81ac88ab1f743f387d488a7078423c44518fa62b343e842079d3e081c750444d879e10a221dc9ff004a00a401b803b007227ec1e78428857f02844fc8039057e10c44ff4437887627e2218c9fb0e6e161c3ad86590e4105860b081630cf90afe15f89fe87ef06b44bd89550f5e0fda15fc03913f610c405089f9014600c40138023115a10dc22680a113f222b401b803913f61cdc047803b0b0e17042f58429113e00c4013802303aa27f40d981ad02b6294415f8347088a17241ea878d0892196438f444d940e12ec1a389550f5e196449f443793f2146421b44498db21b5c0e74447939a23cc1f88a1312ba1ac44c544458e421c8c32986d9039e0d0c3d6878d1202200c4e889cd07e10fce41983f2883f27f40d784350886255412a841e8863028401b803913f600ec0148025086110fe404895d0fa910ee2ec8aa30bb510de4fc87530b0e1762218c9f9011e27fc21384298e6e161c2dc44279142108e53d8396884319444ff87370ea6161c390441f8cb2250a1fcc7af12aa06b44bd83f487ef23244a2412b8256073a1fac93f0cb2)) (q (ReplayFast.packedGroup 6 0x2c5f044e589aa30a210dcc3d18761394615821b185913961238bfb058e0b5c15ec4d5184d091e15e84e505422f1c12382a3176113965ee82a117822edc5dc8bdb179e29245e642a1848e2eb45d58271049308745c94247843a0a745cc421d8542139427382470492138c10e44e784862d92272c4cf16e9138e27189f91666147459a44e39666015459a44e199d6001c67640059a4a001469344df9a661ecc69a44dd89ba27e46fb83d11be913766fa88ad1bed136e73289571ccd13665028e9108523a3a26bceb104123aca152ceb900123aea151c29d173a0a94267825916f10a7615184d704860a7226bc4cf16ed135660e89ff0ce2307a269c14f036e06c2268c9fd0376011c0d644cf96de028c5b844cd979a2f3c30185fd03a5132e3bd87da898b225c4498a12897f20b42ab854e896b171c2de44858f5e253c4a04125824a074a239ca0308ca2b544264465908a280a0b1c9fd005e058c34e445981320742229ca0713422b544d4428585ea0a12222c429140910e62398a0680e70d3c0398354886f230446181ce8863196c4ff4429937a1214503442593f2177409684218bd2074a1fcc1dd03be07321e7c9b9117226aa19fca3303f90afe4fd817504f727ec0a081b7032d095611d814103fd0726243823f03f507160ef807a831308ec0ee813b03fd061e3dd87bd039d059e05f89f880ab147c02a89fc82c30fa41f381cc82bb106c20e8a10825f22b44fc412d93f2177409785d8824f211c501410b91be2812082c22b0462019c07ec23d03a102a62ff8601142500e648a8911121e244c0e985f90bf6284a018ce45122e391a017c69b13f9009e143836f06a1009624d84528047155c2dc401b804e008c018803913f6059c00d8025084227ec50384bb12aa27fc39b85870cb21c8421b81ad12e624fc3d740258036059c01c81d50152009450384bb13f619444aa89ff0e6e1d5c1b987210e4a05742c481cf0f6a25c449f402593f200bc011802504f603f408540a993f200bc0118025030e0ef4084401b807227ec0828029003500ee1f5890a806f3a5c2538e98805327fc39b84b48037041401c8031004e008c0ea801b13f625541fc87af04aa27fa00dc9fd020a04b40b3803913f600dc018803b0006006c0138029004600940ea89ff0e6e161c2328431087205844ae8965015225944ae87ad11a21e341e7827d067e11140c440a988921c8c38f84370e961d6433986750ca606cc0d683cf039e056c0548425085209f42a881270bda172c2e4833f1426071415f83d5097607240e9416193f627fc39b84650872161c25f89fb0e6e23443c6816108b2179c1e7827c897f112432c871e820b0094011802f025a04244fc8a35020904b601c89fb12aa04b2222c445120112de4ff874f0da21c8a254c7370e3d04b601c89fb025a1cdc4ff412d825a12a401c89fb096b27fc32785870ea61c82096c4a9025a00e401d834913fd10e64fe8347087212c652781ae825b00dc01c89fb006200ec001802700460754096873713fd04b64fd88ad08ca27fc2c38431025a09f42f381d308b21e1c2248723086e17241a383d4825b27fc2c38895113e04b422487230e3e10dc3a587590ca606cc1a381cf02b607140e985e70aa217020e2c787097a246448d8a12825b161c45687ad11a21e3422c812d086e1d2c3ac81b3068e056c40184bd120207141f8412d8bce22b42e083bd025912a61de89f889170fcc4d04427919a232c0e743ef8f6a1f4a1f6cc5918dd09066518241194906262f3833f03a60d043c387d90312242a0b3c03913f625540b3433f8bd6087e2f683ea82cf059c10f8039005e00ec01b80030052008c01281d502120fb44fd842707de0cfc21f8a02867f0cfc4ff44559536178a084c10913f1110e4278a0287af2414564890886f7194c30e8612825b04b409985de84c339e41008e7a82cf009401c89fb084e098401d802906f6110c4ff89fb12aa27ec45685190ea6161c1eb864f02ce29ec25484ce88870ef44fc437b86f627fa213c73713fd0f5e09681330bc90dee01c89fb006e00ec014802506f629ec245437b877a27e2098c13107ad098610f8039006e00bc018803b004e00a4011802503aa110c4fd8003096227fc4fd89fd06f611540018587084e098432c8720884f27ec4fe837b08aa11940d9834702b6109c13e813312aa114425f834903a512c6503895507b2281c4ff833f14060bac24d84b08887009401b803913f627f422a8023005e087c1bd803b00520fbc53d84a8886327f42c3843104c21964390443193fa06b422b8443086112c619f8a0308c6281a256cdbb06ca36f2232c9fd02b206cc13089ff0b0e196439044558e6e27fa1bdc9f904ba042a10fc21f0072009401d818701fa27ec001802903aa25541f6837b087e280a223c2e308e50dee22889fb0abe155c1bd877b088e074c0e786a30c9a1a0a223c4510abe111a226c9f9146a0412223c55706f61dec0e7861503a510fe1cc8a770729087e10f89fe8877363c6d1441f9c0607cc702437f92f2251a199ce9b0665087e0128023005200dc01d802f007227ec07e837f07da10a451a89f8830f00e401880270046061c4ff89fb0cb225544fe83f90f5e24fc4bd821f035d0fd645b8a04830f061c50384bb005203f40c38a07004a0fd21fbc2f707290fd617b83948713) (q (ReplayFast.packedGroup 6 0x332413945db999609ca2eccca11969174e6508cb68b9f31dc645400b8016319a2e6c00b18c9172e5de82c0843b172c10e8b948b972e445d442a59d520a9216bcea705490b1e7548eac857b3a9c75640c18182313a14cc0c11899002e060800b18a1091e14c8c348183172c15e82d7058e03041238bfc8b970a6461c45c7853230da152ceab0549081e74e820689b33a3426c45c59d161362284ce890a1116d6743850884c3398c13045b39cc20982271ce5f09c516be72e84e2899f396c26744dd8b5a385218bcdf3062d0b9e6f882e6883f37bc20f84dd1bf9107e20f8e0a8b5b16a42d68de909ba37e22d6c41f1c0d16a66e985a79b7e16966d485a39b2a16866c2859f9ade139e6ac84df800a350a169cd1505a50b2e68982ca858b344416242759a1a0b0a002c2db09be001468582751a3500160028d2889bf137c69b427399b609ca15cccd905710a7e66b829e89c3334c14d42db8b360b6c2708cd109ce3382270c4e119dd166e65d8597994e1656648859398fa1636636855398ae135662182c9856230ba160cbd304dd0ac626d84d505920b045fa8bd10561135626a8c2089b72eec26bcb911749090e592824286332c8c12142a586320a9426b8eb6854b0a9475f43198632136c26b8eb489b70a9475e426184c239dc26d8e6c84c3098474044e389c639d426d8e6a89c7098473f44cf899e39cc26d8e68899f098473e4317862e13747004317883e383a173c2e709ba37fa173c41f1c190b7616e84dd1bf50b7620f8e0885a70b4c16e82751a450b760028d3085a7137c69f42cb85960b4c13a8d2085a7001469742cb89be34f2162c2c5059609d468f42cb800a34b2162c4df1a750b0e16182c504ea3472162c0051a550b0e26f8d3884e709cc16184e719d10b0e2708cf685730c5c15c84e719cd0ae62708cf4853f0b9c14f84e719c90a7e2708cf285370b7414d84e719c50a6e2708cf085330a6416980c117f20b1214cc4d5184909be13782cb05860ae45fb426f89aa308a121c29f099e090c14d826f0532138a1e8c8ad07a227e20e2c1d70136071209bc1d902fa054c09b43ad87520eb22a7c3a9140626e41d643c783ae154c2a74209841227a203dc1d7010201ea097c39b078e04ba05dc1d70176026c03d44bf83ae12fa2c1c1d70b0612fa19fc23b02820cfc12a44c983ae027c03d43cf83ae0712054c3cf140d00e64878911015200e2011c589004512be0eb84ae801300242644301940e0c0418e432383b20c8a19cc339140d16065e785ef179911d61aa8a6d06ad06561ac8a3706a5064e4fd819314960652238ca0708ea29fc238444d889a04222bfc72113fd11b62368a0688ef11dc5034007800e1d92193c327140515f600087708af708044c5457991c22812261c209098515de39189fe8aeb1c7c4ff45739092280a13bc00104ed1506001854087b7076409b4325864a280a195c32b14050cbe1978a0283e707cc1ed432d865a280a0f8c1d700f500d60ea8034835f06bc4fe416f83e205ba225c201089506ae0d589fc833306644fd456f832627ea0c7c18f13f5158e0ca89fa832f065c4fd455b83b2184a134c00704d115664718a048a9b2394502454b8cfa27ea2a4c67f13f5151e4738a048a8b08244f44543934a281a29fc9a9140d14f600489ee8a77268450345398e4a27fa29bc8dd140914d64d58a068a67269c50345319346281a081c10313f1040608089f888df11bc503452f8bbe27e2296c1d70a9d141e2f189f88a0717644fc44c78bc227e2214c5dd13f10aee39089fe85431c744ff42498012131a106ca0512c610a408540418082141c4fd40c1857603045eb80f1179a2f3c5ec85ef17722ef45d38249171a084c5c740c18a060a845dc8bb7041a0a845db8503018209245d48b91053e133c121829b04de138c14c8b23144e2c92106cba3174e083412440c1971a03045c7452b93fe1c7c55b8722832306444fd42ab85560acc0e64529940e275c36884528a4f032406381cc8a4b1ccc2b085bc8a4727f40be8153035109f6280827c8a4327f40a681b70365147e4fc825d009a040228ecc530d5231521c9c3931409041e08389f88a3725c428ac943159e24ea271c4e3166d0a861508bc089b3136474a450989b23a4a281c2a11785090e1218b62899f133c5b944fb837e1abc4fe44f582f205ec14244f38142097411544f194061e0444d8846875b280c1d684ef8f02213a276ce6f12e639c2275cca30e163292274cdbb10f236f2273ccdf04b23372272ccb11966328c6528c9714ca323a265cd6b101a35b220cc395147e0e7a1dfc7530e390e16398871e866b0c0c23c405580aa14744fc42ef85de0e6a153c3410996074a0d8c1b113f90a8e16f839a853b20944148335140d09c64128a0284d70e8c1d9839e84cf10d40ba841884b327fc12c82670eae27f212cc75b13f108a61df8a06805f27f431b802e844b27ec0a1824f0321088608b81230fa1086e336866f039d08660ea84ee8287050c1c289fa81df1ebc4a787da81db0d841ae8a108017086c27282190442091c5ff822905460a74005822504b209ac5ef8bcd17c22e3413880ed171e2f3c2c98b6081db2d9c5bd80ef171e2e345e78bcd16de2dc407685c513f103be5c48b77170e2e745d780ef17890a7614e8b97054e03c45d542a3854e03c41518baf178e) (ReplayFast.packedGroup 6 0x137618c873b0e72090c37384dd1c75107e39c841e8b8f0c642e342758dce09d2162c6e705890b2e37382ca8bbb1b9c2ee429986320a623c1c319048d0ac612183190561030618c80c08587090c3738319058636aa002c3190dce090c002459b8632090c2cd44d98632090c26c42db84861b9c18c82da8537090c18c86e70536361a2c6c243063216322a9c3190486154a26dc2430632136c65e44d58632090c26a42c98632090c16442c18632090c16040f18632090c07844d78632090c26b8c988b9f002c2e745b389da16ca130c4ed04c1171627685c489c713b427145af89da16ba300c73b0c0117fe39d85fe85cf1ce417343178e72378c18b477b8e76386a24fc73b1c3910ae2c4858b039d0f1644f854484c7127c21583c504c612e4124415782ae0f6a3b9c7330ee50efe1df89fe8cd3280c0e7876f0eea049a2c2c5850cd21a0a387c241196110964fc80cd0a161092386c70f0e1a074a3b9c7530cca1ca23b8c78d0dd11dbe415882d039d150e4eb89b90a851db60d58a5703650dc628c897f0ff10da61b4837114210a8e1d482a288c3281c24d84608ed72f3c2f78bcc84df280c6c984ad04dd1da6251815904591d9e45c85650a991d963bf81d28e7f1cfc2a4476384860c6416483ed09aa14746204761810e08f40ff475f82b206c23aec9ff057614e42c884488eb735046a443cd87520f323abc2070b6a0ccc3964755843624ea3a4c7ad0f62073a395c7af1281108e21183988b9b253c4a2400b863217343a48c3f0e861cac00547498532002a3a1c6f718551cee70888cf1c250c665f8814317e5090e121850506311ce66f388a11bc91cb675782a48e57091c06047278a3a30b2392c89108c91c8e492892303a51c864eb88c913591c7e143835f03291c763bb810a8e37013c38bc03d0069140e29780f90a051ab62f484fd0d5a1c4e54e85ba8e2317ac2f68a128e172a7c221470993f2074c28684248e0b27e42f385690a5d12be2b684ae8413254c10441858faa06143e94093851609da03ec09300f91c0e1568701877210622a1c8b90a851bf671c8e4a84df366c10ecdaf1b8903c610e80f104dd1be609082688def314c0df8c548deb36ec1ba8dbc8de338a471c46ef93f2028408046ed98f6320a09ac443026a049a375ca05117e1e044a786b48dd31dd42be42a9855e0aa40e646e79a0e130468446e58f0203ba371cdb31b9101f603e81f08db70f0c4fc46d380a2190a365c3a9072d0cee4b1833a8d930f0c20c46b98e12074a35bc5550a591ad608581690a8d1ac62838aa108511abe4a78781023f1f4c08f87da8d5b13f42f485be8d5728144a788b70ca915ae4fc85e70ad614ba354c48308dd1a9e50187811396049a352c50112c61f4a351c8990a02158439f85b8841b28143c0862504191a86279869f02b6240234fc4a302b213ca32aca050aca195234ec49b08d91a6e3e587c90a8d1a6606180c503991a5e0f581e90c251a4e32281b08d1b281c24d82288d17281c24d8462896b155c25a84ae8d1326e4503844503c210e2343c2a1156615da342c1e703ca184a341c4f704311a06331865f039d19fe0bc81cc8cfb028c05085028cf71d2c3ac84aa8cf304b421481230ac919de32b8653039d13e627c82188ceb05541ed462b85f2030c3154673827a05c41ed46718cca25e449d4661940a272c3c085788cbb157c2f385bc8cb7074c1a087871005195650285470a9a1df431181d28ca322ec45e81ce8c9b1ddc2be41c18382071c1a5464b839a0fe409b4565922624540e943c78aca0f1a218c17513f610c4254464984b215da11ac233147608d2258c9fd096206b2323c65912a2251a322c25704be2842321c03d018a05cc01a4641851e09da231c463140d18fe503849b08da18f60f581e9039918ee3a5872b0aed0f960db81bb06950f8e1f283e30399063e0c78a55032118e60db81bb03a118ae04f862981020f3a313ca07137222fc29846158b1e14b21d7c3af1136280a309c2b5056e0732308c8c5118e073a307c8c50f1615f2306cdc91b9612b46d78d911b35182e4ff864f0e6214e2267ce49099d18267128e3a8b97389471b42dd9c2e37ac16e45ad9b8237522d4cd971b61169e6cb8daa8b4b35c46c345a39a8a356a270cd451ac109d627082748b4332a465e459f9952330a2cdc4d71925165e63f8c928b2b31fc64c44d589aa31ba158c2b11895164e6188c4a8b1b0ac462244e79862311226ec4dd09ce16b470c44dd89ba389a273c4e705ba16a46f644e789be169c6eb44df85b616946e142db8586168c6d642c3858616846cc42c38536167c6c4429b800a139c6b94005800a137c6ae4005800a0a6c16182db1a1d00160028d468537154c14d859b19a9154e26d8597197d136e26c85951955136626b85931929135e26b858d1901135e26a855318e1135616484d518b50b2615882c9188d0ac616082b118650e164ff817503020e144fd445f8cbe22f40ec86330c3e117a1bdc1d9118e1b5c1bd421d843a172a137c21d177a09bc26d8bd48583087416084d7177d098613084d88b8b09842e245b38b661712303ce431ca918167218e528c07390472946019c3e38ca2ffce1f1c6117ee6f083168bf336dc6e745f79b7237322facdb71b9917ce6c78da48bc7359c6be45e19ad235f22efcd691afd17761698d5084e7)))) (q (q (ReplayFast.packedGroup 6 0xe541de858713f119ae335817713f923f663481e318d51c3e6478c9b0e1d23d608d81028ebb1d4c3ae48f3877a27e2475c7eb1c792396332851a8cff2814489854682f705ec33f433f867e2392474c5a104e9239e2d385ac91cb03f40e8808b03fd0d5e1ab8a3b06b1238e127876091c30e74538839a8af3050c2bc48df8786237605f839c860f0c1c1ca48db893613ca46bc8a1073d0b2646a89f9176e1dac16442c1858223565c68213171d21b66428c9710d9111e24d844691a71d146b148c7940622642b08464916b0ea4459c0bf073522c63da87b7039d22be24d82e309060e0c5448462915b28144a7854691470c3c1ac489d8d821b0c0e742c1858203c43b58bb88ab719b42ad489b920e2b2c48448938286042a1ccc3a50731223e14884a30e7522261b1809708e9220e4ff87330a5522064ff86c50a5521fe050887a90fb0a7c6568cc08a8315040e9487b869e29d41a8487984de107a43ac34b0e3e0d5404b81d0853f180414f42758c0209d215cc6010571176e30085da84e7180413940058c02001214dc60105350b86170827f84fe09da439c8c912de2512438c35506a60f443c9880288ff0324026803488f711ec23f885490df05641fd44a5892e129429f47298b0e1ccc39446ed9962139427586ec82c727f428c875302c520466b588111ad921b61208cac90d7240456c89028f4326e43ca442d885a0fea11fc23f047228420a8c23b02a21e82390c6350ab51afe35f872090d302841de834e8c03333c1298ccc818318040608867189103060608c6090cf314c62a8c4114b630fa432cd8305f63602341c58b0d05218e25d86cb85d61b2a430ca050c4a1e0442fc53715b2042a42dc44513720caa227c58713f107de222844f0a7d055e0ee83e102ad07d64ff866510290296046824f03ee29740fa4079814a01e41964281850209da05ec17b017921665028579158a153242bc9fd02ea06a22c8c58f0b22073a42ac1bd03722842429c8bf089226b2427c5570a5920ee4a28ab5127500ae4fc83bd00551ea66e28dc709d2369c2d346a58eee1a923b2c76f086d188650289b90aca1d9c3d486210ec920d672584e283fb07f451981fe8387070c0e5834a8d27280c1968a33065d17664dc85348ba717642e98ca3194a326c5328c8e8cf728144dd810a826716ec09985b888e311144dc84708cf3004400b828505120ee41a74535940e14c456085348bff27e433d8678893f27f41b0835d07ca1a4a18bc317093d0b1618b85fe853f0a7c162429985323182300c0c118c5127e24f860085a7127c71742cb85961b9c1698d528ee70b2c6a7474585963532173cddf05cd094e129874513f51dc605c8834812700540494437816610da2a1c3e90a8628123b3c76714091c6e2c387728d8f226441d406180c60182212c0b9084902f605e871a8bd71eb43b8406f8a86281a036c06f00da0c341ac44298b0e1d2c2f584288d3b1b1450386c70d3918ee31d89fe8c1f20c4307484d940e26e445c89a28b0b1edc2c24717809a1c5a33ac3e10ce91db63b689fc8d0f1a1c4ff45938b8e164a425c2e106b521264ea8534830b25540c248478f02253c3e9484587be0f840e648438d8a14c241dc5611075210627e87d8907f058413b483d9372281a41dc7811396214241ccddd05cd20d641a8a0481270f8c0494837904a281a41ac5650c4615e2417c61f0ab516162888584905327242a248218f021a92084c9f9020e28a408444ed89da17fa38bc0bd02e61c5a40fc2c909aa0fb437b8c3e8e5b388450286091ca21714103872d066616d427180311c951dee6e2841f8ef6376420f4119823217bc4fc481d8b7a2a4c2df46cd8d9e1b340e7481b85762afc2ba4437886e1de42be48199ad629cc6b645ad8b5a0b723a3c9ff0e8e1cbc2bb48178cda233449d481593fe0a845528538852b25bc14a4813992e32b239fc9fb0a021cfa269c4d313f9200601f81bb033503f611d80fc8ffb0bac3fdc48308f111c6503849903c211c210ac21513f11fde1ef86408fdf04f40cd470d99461c3465247ed813a07c23f5c49f1c591fa621a81a88fcf1cd44af85448fcb157c0e947e3820228f4081467582fa19d23eec1430a6d1f3e0ad83da8f8f1b444ec89ac8f870d545348352827f04fc2bc47c193fe19dc25447b9815e02ac3dc89fe8f7f242c5568904889b02841aa4049809211323d4ca05137222e43d447bd8e6615842dc47b98e6219dc2ba47ab8d8a26fc4d647998f3227f23d4c5791552151a3d3c6d113ae26b23d2c8910aca000c1b781d08f1f1e3c2be47a3937626b23d0c233146a08ba0d7c9fd035e28a40d8479f827a093c0fb479d92aa251a3cdc2590e9a1e6a14bc97f052d1c7650281cf0c221c72305c60b13fd1e6e050822a80c3018409b4799808e1e5e12e81a88f2b22e44ea89ac8f1322e43c4460b8e9a182a3c5c0a1020504ae045832a821f043c015807303a103d607a818302551e264ea83f31359062e3ed811f0316074a087c9f9021e025c08347859132228450182df073d1cee1e580a1069d10862f3842080d30644034856e8e730bcc36546578b22195c28984f8864b280c1928a75064d1c2e1e68a71054517ee44a889f142515ce501870b0ae5091e18c8c4113fa27ec61686f7048e312462e44ed8e7217ea16ec73b0e720b72267c4ed099d) (ReplayFast.packedGroup 6 0x1d92466cc7b190616544d248879b6a3722442c3bd014204223b2c4e11312132a2eecc7b09b2090447445718b1215c22a0c3b907ed141e28389f8834f22140d18887034e15022adc0af016a1d92165c8cd0d82156a139c2730595176e2ed85dc858f09cc2ee4207840e0b1a15ec207057917ce49585f2931b24ac6d0492f9256367a14cc299125d0306060892e8573331c15c492d98be24b248ec213123921c63e1887091ab26344ff47678ece280a3d4c7a913f122be4c689fe85770aec4ff462d92de18b23b8c8bb11a91a9e4578a06888f111c503465781a61dc221bc0af086d024e00880928c6b27644ff45a1917a18d2091c6a71405045e08b812285c309e417040658f62195a030c06500c110a621489f88af715ec13742758b4209d2088c2eb116901264fc8111009107160a1895282e727e41de80a102e6147c31e41a5810a07120b9c9f9077a27e412e80a1034a236a0b8c17302e2073226dc4db04e9046639e872f095502564fc81190129278e17b88b290db32b42cf486590ca21b2212c4490f4103364fc80cd0849254e502894f0f02042a3a0c89912a61d024f0c3ed0b2916862cd82410b411d063a0882893bf22dc502421d843a0b9a2b1c197144a158a123c247125924ce6bb893293b3161c3a7898c9383096429c4865938232b2013c02710c9274e4fe8c410dee00124e7c9530e820f12363c6a715021b1a2e6c8bf0b9927263a58576930f261c4fc49c189d6323a35ec6bd04e926f60cc8143021524fe49f89f88f0f244c3c3890a91bb0ef446e47e3814209743f148b3877a22ca4dac2d31c791af64b285a08c6b1af431a43718f1a0dc2427c84f0b7126c63c9887a935327f462086f709b1261661689fb13fa310437b8984934f357c4c449a5848232b24d1c96f117e17343d7472d940e125c39649a1807e06624ccc5270ad5263e66282b8931b1aec39985768d9b086c366874f1029262e62e892c8bb3281c45f85d8931335d4499498784ba0a4a4c2c4e707d9260e0f281e70399017e12b826880b7016c02f87c2930301043e9497b89fa15923cec7af0f3925de0ee897382a613ca4b5c6d1102925a629387ec83f307e452581fa92cf0fb4642496587da165a4b0c2df120b0d2c1ac4509920a281a283c5690a0d0cce28483328407080c102834e8ecf26e43b3495d8f0222b24adc565120d11666d7877a86b30d641aa828308b10a7e660829e80ff027c264807300fe07424a8cba313f22edc3b5859a929b028428f494b851209da4a4c8b70b99154e2a98274842b028c10a47a9818e0274080479d916e25bc2e64485919e1214502457b9b3a36bc3d4857b1b8918d631a882e843316440e78513043118b646486590f39185e4a48a048ab7185c316855a9293272c3554941937e1afa49fc0a10fc50aee3a983bf15760aea49ec781129e272c0854939878e073a096c59102591eae46489d50f5516962d185a48f1f1dd43c7439987620e62421ca07137e210a16dc9ff0cb21b142ba424384860b6c6d384e90b591e763d7879c863b0bdc18e46cf8f0211922b8c6cf0ae1191e45b8646909f045c2de41a5834a0402082c07302091de60938779085515c62b8884e926b086c47e491d8b0e247241ac6030fd620d23abc4e30ead1a9e2b086a68deb1bd40e88dbb06de36f247ec94f0f5e251a454c1e510391e8641287a08a7b22a429e48359c7a38a4257ce4f1c7220d43ab414b8aae12ba09cc14b02711d9e3c081268c47281405c80d30c461d9a3bfca050efe19fa46ac7790f1a15f2392c55f0e4921961ba81d08153129c24d80a88e0b04f40ab450b93f21d4c14d450781ae034c210850715361c12212c421084a142c5508506903f159448583d70f0e18c40e9481d827a0f6a396c2f704511b9e31883d68d53281c17586a88cd322643344035903a16fc28281908037006c01a40438086073a300c7ff1536200a2dac5ad048615ee2568d9089f716d419944df85ee1c0a18cc4fb0af50b7647e88d5103d00de01b872c8487219446a88fd0c020b7437382430632137c6ea476391fa23543b144dd90ca23f446a860109b9169643285a48be721942f9443b90ca10ea158c8d505610b0e43288d511fa1804161459b91aa23f42cd44d991aa23f426c42db90ca23f446a860105b5163646a858c8aa7235447e855289b7235447e84da89ab235447e84d481e3235407843ed91fa0fb226bc8fd11aa135a2e7c8fd0b9d002e47e800b18ee3232103c037040d0cce01b8332926721946c5492f91fa31d2496c8fd18e524ae4328d8c86ff19944a788bf0f5e0dfa494c6d70db2061c493c21b128d249644c85050b711a9e44c86a6924727e43a7842108ab11542974043884e18d44804035808600d2490ca0708ee2984237491f8b0e10842e1491d93f20f0c1ca491b872e290c1cf47078c5e245444d46b98e0e1ae204ac09502051c2629383948ad70ef41fb429b93f2161c453856b0e11001647e886511aa00142d284e505351d5e01b85c50ead0c962228325123326e40468a029213232428d459f8b3e0a7a482c8c90a51206650389bb10851f664a788bf12790f261e482488db7056411a413982720f6a272cd551031070e64e84e48383281c464853e81db07040e180ec8b8316f454a85c08443084c2c386db087d048e1108123159e1f62481c7b30426)) (q (ReplayFast.packedGroup 6 0x20943d54531940e14fc56b8530903726ac50343238cbe0c8a369c81b13fd0abe15786d2939f285c4ff42b39056286a05ec2b3017923be4db89ce8ae3209c2b8412f914204ba245c0af016a281c4ea848a91db128c1a845bd93fe1b143998a168ab7232450287d9129226e433784d711da23bc2ad8852806b16f41298034929b25344fc4a1d93f20974015499392de23f23cfc445137624643cf41f992de287202bc34b06ad00ae4fc80a100550116022805703f1154645f88188a5b1544296418f831e27ea237c1e3088a264c23746198c322162531ca05117226ec32a484991722122236c1e3094e265c2364a47948e281a299c533140d1d763ae89fe94c3084c4404a5b93fe1d4c22481f48eaf392c741875692ab184c431483f855a20fa225c23f02ba215422546e1940602341938a05117e1cea1a4c9fb12aa14041a444af940a388425746df8dc21b7c2e047cd874e0e8c42a416787a2229c0b388e084771f341a087cb026505be11d81b702dd27ce25d849913e5295e2608892878312e41e0839e895f38a4257496b8d8a26ec29f44af9c6a00c425744c392d627fa140c4b3098509e613c828087032a543eb412b9406121c1c0812a8d071edc10d868287630ec44ff4a5593fe1ccc44e8a16873b0f0c1ce4a3f896206c40258a3e805b06c401681a8947b1a3c0d5ca550355257639985bb0b7a13f42ae856491bf0d8c195483f8752237a12ac1e30d8a09523d1c83f0399153631289bb0a99022e04581f88e771114241853e8ccf11144dd89208b9727fc2c38882876f199c4ff43538f261e441a9411593f204541db8106899f1e4c39d43238dae0c8a1f0c5cb099d0a7e1f0829e8e3f1b143d142cf859e08fa268c9fd02ea10bc38f84d112b917c62f881d092bb27f431c81d1029e06ba11bc15904ba08da33dc6250cf50aae1558a3c914705340da4231836e05340d8406780ce08c2291c9fd02ea10d4524405d93fa10d4029852280b3017402c83548ddb320c3878c9d0dd918de0ad86370455007e00f8019012e0d2c1aa43098612228a432c2130729135e4ae8a0487c30b042e38c491316321426b886507d90f7e1f083df0d31294e4ab83929167149c0d2422f829a08ec117822d03c61922153c62b0e0a184a0abc62b02ae184a0b4c9fb037600fc4de410b8216151c0b482a69083202c42045a585be22ca26dcc8f09b5158e2b189fa8047226401145679a821692296c5670a59294616c844a8c9b1e3432642f1801a0bc4042c08503e113ce0a684f2949f129c0508072949b1a641d482df072d23363d7896f1199292e1aa83d10ff129260dd804b0961082639e89b3041123363c888a70ff1218615682208b3f0ef447042c398f6323c12082c287db0b042e38c491316139c1f688cd18f61364120859e90a32184502472192c621421a1c3430e411a3e12c868e948f11242984a45887617d2521c1610d192906502878112c622642808450947f05340e842d581fa0b5411f41b582ea18e40da4a3d817a073251cc699072d148e12e8522805300a46204a3782b621aa410c8991041192e0a1864a90c3272c4304a33829a08ec1164861940a258c4304647830e191a08dca070d8a26fc299409593f2025408d492992de24a2518c8990a021142517c737145710ac2ba439d8a4e0e724e0c699073904064e0810080b7016c0e84a2984ba0daa511c17f14451a3e0ad868f03511fd63a1898a8fe31fd43f889068d930ab43644a27892628421e4c49307911ae64e586b8902712640ac822a80eb320c409829e80e301c403a82cc944b27e4029849b130e028433c85268e130f0c3844a2382fa0732406c0530786203416647c7917e1f1a510c6c50e62285a50fc2fb0e0128763d78927929e22dc4934a1b91a217aa299c53315c214c2119c9cb0c3e20bc2b0873302b60c7c1194a1993f202fc4fc825d01420ef40874a178aea2a9c29c4529940e22e42944a15995a0ae2507c0f10c6a2ee2483c90b155e241a4ecc74513b122be27e85e90b751ef62c587bc8237046c0e843b18b0e22ba1d2c3a507622382506c3f10c01282e27e85ba9413281c36889d70381280656988c693ef35e42f945cd8f5e1732275c8e909d617722dac2c30b6921463c087d28b4b355426585a48aaf226427b8450890b121423642a5877a1c2a093c55713721e0444c812705be0a9225fc3bd017e23821b2c42b11050a963c089b9097e155c051876710a20d9423a4207840e0a92287c3410a1d21de43b856493df0bdc4f749f58c261a6426449f383c21ff228bc5170d0527c63c9879110d127be1de844c92d3023c278418b826a062c22140cd817203324acc2b512d2184a32dc3410cb614341a2490f92b2243c2a342e78af60b9a3f6c7731ac517c601f819283d717c40e940bb83d602ea287c50f0ffd0c6e1f4816106361fb2017c02f13f927b60bc881c893b275424e845a92e7255c2a3810b02d2062a43bc55f10ee2142382c1790e091bce24182e30049113624d844c8d73073c328861f02150c4e24d81e912e500be34081cf0a2e1d34017430b8d761ae437942d786160c4c1aa42bd857a0b5a082c25d01420ef408249eb8aae049a3dec89909ee1ef24f4c6a9150e116a4f3ca8708dd279607884e693b3358c4d2cd79125d116e175845a9023262449988110b461c34474492b9a82) (q (ReplayFast.packedGroup 6 0x2152128c48904a20e9c1404823940a26e4411445780a6115a40ec3e910391c4e04681c88b7f1c4c2df4661940a187c33046b193f20ef408341ab85c61ac20d4c1ab035126161f483e70a4d0ca600e8283065125b650384bb063a0f9c2bcc3e908222662257ce350c0612ba11ac23501fa0b4616882ce872b0ef417a83948a3b27f461f851d10250646376898e80d3281403481910f4a15e21f7c94f0eee0fba2f6c5ed114a131a1c1c43915120e0a3f4c1750fd1258622284831411110635685488047140439b8821004622c21e4c441079118de31b89fc8e7b1cbc39e8a1291eb19944b88946807712ac01d48df940a22643c0865d115e21a635a81d28e3f22e438f45e1875228e22efc5df0bc213946b1485f8976217a021c7af0f221e3c021485f87a20bdc0f644e78582139a421c2f710d11e5e4fe81590f2d1f56502877d1226133a0f7c841101613f43ea41ed8c2610620c7c1ef03da063a409cc491315133e2678a04863b12ec18e481185ee27c21c5ca11122e0e2a406c8c911c91fee42f8a048c7b281c25d863d0639061628081848fbb326c658473f9aaa132c4d345598ab22812192c9b906491cee0b086f28b870b7c02b44a98ac2170a093c66d116e12a409347118e7a0f121a7cc4113fa27ec616834e8e0f10841454195855a0652193c44512320c9a359c565120d1ac624b87fa82d705ac503455982861f7456e85588ce7281445b856503a61df445645d985be0bdc17d85d9140514fe253849b0a7d18de0a681b7036516863d7865a8ae30c74503454994c6179c14545418a1a2042115c159102608ac253853a85171ccc145415582aa27ea29ec10d100514be45c87868a0727ec280854a83f7054c33941bf837e1acc4fd404393ba15c402141c583f607fc22281c489ab1254124c441049107ae4fc8a050efe151c35a84ab0e96140c0f5852e899f151c5558558895319b42d044938d6227e2246c9db0eb225b429e4431940a179c2f4871113861aaa1f6c843140d0d3e37b83ec861325c43834187830e1f4a183c3b912c107de25381f6853319944b8893a851715742e042718aba074a133c9fb0cee258c312873e84b727e402388f4836b03b426a419587721e120aac5010a9103ce3db809389ee211a048c1cf0e92145a031c9f9133e0bec25d82ad078627fc432891b060e228406380c902c2024421880a713f6281403180930a4e05544544063933e0bec25d83c3055a2194053806313f502464fc809113f9024e21a82ad0516024c40684c101dd029e4ff86590951024617d84bb13fe0f0c1568865133e14ac39b89fb03c2018c25d82fb0a82031c0648161133626544cf849708f21cec138888e80c706d425d82fb055a246c4508541018e03240b089ff079605d421a805304ce106c20e8a0500c612ec2a080c7019205845028175132a1e4c14485271152056c435896e80c70b34406806306fe029c372848d09260a6450187cd04b606b2031c0c70192058415684bb140a014c21a899b05f60b3440689930dca03bc337866d140613043bb81cf07e6007c3d18309032a0d3c23c809101e6018a0dac9fd03c2133a031c0630369133e25d8541018e03240b082fb132a267c0fa89710142096424d86f30c6e280c502886b104a133a184c833105a0c2450140899406022446f47d5958a1f524bec15311b525ce6af876393121d8c6b6490d941e2612257ce3d095d05fe4fe817f009a26aa1c4c91711590d6e1e888e086530b8c1a5835a82d7125c1c4412582d61f4419481248f1f232c3c741b393fa06c451681b2908722fc42148f392de1e1a455ca2b13fd2066308881880370adc00d4843937614c238bc2b70e2d19ee4b1867a9023202c1a2480f87d20c0a2a0c2ad0a8101be17d82df00de280a374c7490dd11f4e464896f12751d56464896f0ea919ee33d8a048ec72624408880f1ad518c61a085650c6224323afca0713ce10e2081c9f90936028412e8073020601640e8472d894e125c4354545913227144af873d0a8918662b2861903a5188636287330c910d364fe851912fe0d32004c97d001112d641684b489ff281c1ee84bb0e590b7625c82dc875f15542e04009915600221d6c9fd085e1d7a1c0c3810fb50e5e3c9879106ad0d66109858711e6238216ec3bb04910a662468a2683e3126c1ac417b940e1dbc42141358ec60b744fd407b87d211ac1f384690d3204d4309809f00f504d60bd87af026905ee415882d140a07e44ff4135826a0fa41f38699140a11ac23484bb072e0ebc1d48767011e027c0f8413587d20f9c34c8469097604d4502882d105607e44ff4135872e0ebc50287810c420ea41d78a050f0226e409a84ff07ce27ec0bd83a9075e28143c089b9026a233c1d6897300820a62310c94f0fa513fe502896309fe188214cc22512a508ce14c8c5301821e0c6168c2b14b23152093c6c10465047e41681268217047c085407f83be01fa26aca3f13f902562f7809486870f744f940ad815a0d0a14fc4d5053d24a64648928942f28bc4ff450f8172143a1b2c36513fd1a0e362871a815702ac341454d8a9a28124f4c9d5149d26ae51489fc917729244fe42f183ce0bc2118c23113f9193645d864c8413227c104459f85f6167a331ca2113fd145e331851688b7116c503490f93d2281a411c90f14091e3e411878e8f57) (ReplayFast.packedGroup 6 0x10bc43743b78eee183a0c0c181076e27f22c0c8990ecd07564fc8bb70b0207522adcda70af514764fb82930be513962c3872f13910f2e14884a3079621fa045c23d01150fbe61f851c85cb2694319829389ca357a024c9f907860122027c9f9009e0a4a042c09f05ca021217cca03105a27aa17ac62b039907564b387270b2505564fd896302a902c605880b30db2285a0c3c0a10d3e29743b4417193fe05c417b8a0705be280c17d85090d9e0be417a855b055a061c0ea847f0892141444c83ef1409156e17b8a0705be280c17d86cf0dae1b64458855a830f07344bb80a9140905c617b86cf140e1b5c36c82f905ea288c0b889fb0cb2061a367ca0505be280c17b82fb10990b06160898b125a219c27342bb93fe199415d41a9835227f2360cc4113c91aee22289bb0871182e35d860a8d43009444041b5836a27f233dc9ff0c5919ae4f0824110f919a64fc8bb70ed61632331c98b0e8603c21afc3b9003a0a0c2e141b586c60d7c0da465f92ca1d0c2cb436d93f209743c54367837606dc18342d993720c6c3d341af8c720d9c1b6885481db27f407681ae85ab0b8c24b89830da90b3e16782d901f90b3e16782d483631654387414f8932078436a404793fa06c40d6814f008e0d2a326cc8f0482325c50a42a18cca0a82320c669140503c6078898b125a219c4f2451d879e3124496851d185a27922e7ca030f02272c50081228323173c0c843e1801616542e9870f07c10ac61e782b08c6735ec497461b9af626322f9cd7b0be518666bc898c8bbf1dcc2ef45ed8ee635922e3c7450bbd16963a28d64857332bc15c42338466321a060c0c1190d16560608c88801703040054135826a16522cbc1350b2d164e09a8c8485830b042c945798582171a078c0f10b250bc600a82f089931b042644551881a15e22a1c49b10210dee05a86e886530dec4ff41e789360ca20bec66503cd05260a48a02827705f409d453d8bda27e229cc7e913f9115e22b89fc8a2f05e440e450f9092281a18ec31d140d13ce4b58a06864f26e419344f1938e1f9a037c2f700dd13ae33d8a0489b722dc4c940b7816e143a26cc551140d099613289fe834b031c0d244738a7a27fa22ac45513f1052e416814a87070e0c50341fb83ba07ea00dc0c9003510de3da878e815702bc05543d38f5a19321d8c7b10a2d0dee2c587b884e73104119824706f632e4139898f07a624341d843e3877a1f8a0c8c5d303210f864c782728323064413943d399121c3a1e7c0f10b8d0ec66448c8503850e1e64782410fb902b635d80b10ca6186c056437b801632242e9434d8e9e0ec21a4c8b90a7d0ca625381c085b727f432f82da863727fc415882d03f22812178c3e30c810b6e4fe875306990b5e4b7894880cf1364033428d82861fea0c2cd551abe35043b1410993f604241a4818503a5099639882da834b0bb40d2401380260bc2124c9fd04b2056c51e41e78e9a130a073c63306f5020e13283d30491019e27584da804b00942c389f8805f0bdc25d870280570bdc431869701050096012879d1409009610984bb004a280c2b5802b03b2184c04e82f0805712ec109856b0f660ef40128a030b160b8c215849b01420c6c1aa83f307c1009601288b914090096050849b097600ac109802505f62b541468825105620b42cf87b3056a27bc1c388a105ae0adc5028781005e0f3c047847308562104448888b0c3100be0f081cd02c207640e780e70e4227ec0fd896f005d009625d821300ce0b8c0d281e70049019e0f084bb00561b44109832900561b44033844513590ca6194854308d2281417f856b077a25644b488e08653078424d84bb05ee11e217fc9b9140900ae01589fd06fe28120f3c2b70ad501fe1d485a480570ca425d82130ad60bdc34b897d06fa0ca425d82130ad61a5c17b897d12b2023c30983bd11c2280c1098a050b0e26e42788825077a079c17f88db09360974015814d00fd0ca621b832913f910de46488e4865325bc464849b00ce20440f086a085330084194417393f2014c4c3406793ae27542c389f913de2a942c4899715c2129c109866302e6198c4eb858713f202845528997094e084c14c84bb0ad61a5c15984f3085627f432f80670a710a6633189d50b0e27e44eb84a710861e4c5528589132a265c3678755086e28120b9ca03063625bc367883b12761d5414c89fb000227f41f2866b029a05cc0d7431b85ee161c4fc821309760d642b58311061e0adc34b831b08f11b3e05082f712061eec233821b09e614e44fe806784b2019c3cd466393aa161c4fc89ef0b12265c10987af0d9e0d2c0158a1d04b227f440a86630d011b3e109858713f20bdc3d78589132a280c159889908561d540ec84bb0ad61a5c4ac808f0ece2812331c9950c9a28121f0c64d14090cce1f083328b6f233c46485708a7b1964331414993961b3a09dc13b02920fa41ed451187721c2a249cda704dd062e4fc85110ea6124a099c53d0ff1045e27e81170b6d04262808132812f1ad40c5402589760584241802480b327e404b805902111ca600b800f0026281c0b0863c8dab120c25d83dd08f1168e4c4893309ca168a1e4c25f079110f64fe8053087a1e5a264c65f0e5108864ff82210e6615d20a5c6d50295020e15a86130d32020c26444898eee073a1bec2b51166184a140c37d06ee))))) (q (q (q (ReplayFast.packedGroup 6 0xa6a06ec79d09b6004c10d40078172123417582ad10c2000c23780070772106205cc1c105d60ab413586c503c627e41e1825d0f22246c21f84d5074e031c06481ad02c209dc236896f10d5001e45b894f0faa02e421087330e0e037436f85c10caa227c44a88590dba03ec00340d781ae1c1a13bc05502b61a443b640b98172034c32a42738d8a281a0f5c9f904ba1bba04acc8f0129079e3c8896f1216059414a4137827a04da003c0070955074e0f18576835b11ec42a848f087105b651b876c82d7228c0e8400380061c5426d8a04824f1ccc4db83c4822328143c086b8820724542674101912a12aa06ec8b7129e1f5439984f30b760a2c04e895d01ba074c26782cb091103a66a482e0812b259c177406192ce2782019c0fb01ee152a001c69504b21ccc02a8095140a000c3ac874b154e17244a781c101d200cc50182df00c2281404a84bb0f39018650383ed095223bc25389cd02220f9426d896f0f3a1ebc1f88415081a102c42b810300c20e0443887930f1a130404f821b04ee040404e4111940e09640d6896f08161732080c643039903a60bb89ce8067000c55385c900660374502809501d212ec3ce40e9916e281c0bd866d0b79000e50280950d2a0964399805513f20ef40888a0709b20fb417d81c101d2280c0b681010e3205dc0014111940a025425d879c820725bc3d788c904b214841b5840b049206b448081bb094e27341838a0c81d319ec4fd89f9077a096439987ab113205b408086ef0f7a1c643368177072214940818110812b049c50182df0d16388450288bf1376070437b894f012a175c5db83cf0e9e1a546208c490cc606c464785d1154e049c50182df095a364c6e8825900aa132c286851309b605dc32c866d0a4232e413980e9185a263c4f2879d0062298c3c487d50a92259c6d3870d07521c0c64b887d1aaa177c3f6843b134a17d46d984ed1b9220e43f5816b0aba1e7445f89bb0382253c00981f90c2a265450186e1049e023424184c1065605a41a5416b9d0612bc20f84931312357c6a08d4881d30dac4d1409581d2281c50281271406079c38c879d02d602520f3c4db140902564b7879d03820b7c4fc83bd116a015412c87a90d2a1bbc1b6857d019211dc04a816101ee199c355416b85be05aa074ca051376070434a812714060b7c4fc83bd116a096402a87af09b6068c38c80e90cda1e24001c94f1376188c4fc80a106da14841a4835508ee0d2c0018672838327ec3128372820727e4050852104b6040a080c9f9014204042ba41a382ee05d43e9412784b2183c3ac85d7154e17242ea85d10066037450289cb03821d043c088b7129e22644e581e705ee07843d781270fb6068c2c181cf0565068e23188c7034607aa0e0ca0709b207042c1882b0ede1ebc493821b11f211a2154c2a90e0118ce4b786468c1f226430780f913f20ef412c805502da0db423b86168c630c6c4a0460f93f20ef412c805504261bba170c5ed05c900ce44c80328223281c3b7811a812b27e41de811102ea1ea4189836d0a42184c4cc878507ce0b8404a85be8bfb12ec2b5415582aa27ea2c6c8cf0ccd15f637f86fb0a8621aa0aac62502a915a64b7881681f303e407b803288ef17f4145416b940e05ac52f847689e703e45054477940e125c1ee84768953281c45c84f288d322f4417445d83c21a9a080c9f904260ef408043d39d0a009474143b78f5a0eda1cfc2f709760e7a16cc8b905b107561f781d4875f0c6c4d641d5987e27f45db8ba30ed616340ea433587ba256c5024311991e090435e430f8d4227fa03ac24100e90bbe64b82d5848221f20c1cc7b0cd505b64fc83bd127d04be40c8a06823322c4423409d8e660eba019c7330951004e50281190002004c04e89f9025e02744fc8013023212ec00080b3016a0bac3a483b713de126c1de83130a4e0c44470894d0d2e00cc1878334825f04bc1898526825f280c22e87b3097615aa04ec8d10f1a1ddc4ff894f0f5a15f44c8899f0a8e2444004896f09ca0824506403b9a961382009c78d07a605b40c1896f129e004c4058132802704bc4a7896f07a60c6c501899f030605b4468878d00260e041098809100e00ea009c96f07a6060c4eb88d10f1a004c4fc89ff0ad20272099c4690ffd04be4b788d107a60bec0c1816d13ae1e3425d8133025e200c31886cf12de23441e9878d030612ec0b682fb0636280c0998001001e183c18d8a03030612ec1de82ef11421a9431989fa825f12ec1e9816d05f604bc07782d50f1a23444eb84bb07a605b40c182fb12de04cc09780ef0d9e18c2099c133025e2102367c01313fe15a64fc856901ae034c0128922813b18c4300401387a60c6c50184bb0002149c4cc8613013a004a16ac78d11a21f8440388090636280c4cf818313fe009401dc74713fe003c25d80010c6627ec3528687113e0b543a8803a8c670fa40f287fd0a2e056c396460f93f2275c4ff80250e9e141c16a881e88d71d4446a446981ee1f5a188c0011331046608c83dd0621046608c831189761bcc5018a0506361eec3b8411993fa0c444fc8a0513fe0024012851912fe23443c683d307aa26544cf88a50f7e0464295445d86361dc2188c311140a20c41e9431187d212ec000899900670fa4000846908ba11ac4ac8527077a184c01988e106aa0acc1888a028be7) (ReplayFast.packedGroup 6 0xde502823b13f2007c45b894f05ee12ec3d783bd13f605d444c893d0f02260411284070831007e170803908e60b8401b8a030072161c36287331132007c25a8576803f0b8401b8a03137e158401c8587003e1b1439987bd124a19042ba8577096e057c0a3825914a60c7c0c786da806f00e417084730072161c01b809d0bd2035c1708a0513761aaa01bc9fb00b2281401c8cb9174615e461682c10362263c00f815909460f84647823b02ea1bdc16f84ad0ed6161c21782e10d8a37443998da70a5615d41138c4109a606a4016806309ce03fc6aa8095176e254426585e30fda09d44fb8d4b030a17d413b8839062e38846d385670af6107c1698e291c7e181c10d84ad0476369c05a80af118a0d0c741817b006e364c4734059869a00e602c8a030072290202cc9f9003e011c16f8039140a08ec02c80ed0b120d64056826681db00e413282e0815b22843d686a480b300e430582e10d8a0ca44fc82df077a007c4448a05137608ec13285890c22129412e84d0808f09740c34039940a0b8401c82e1003e27e4023823b05be0d641d380588073280c01c82e113f2007c36287330aee09645018561140a26ec1de86c50e66048c3de88990292047c3b7884f0c22198430f819d0616061a02cca05047627ec0ba837f00b1011e4fc82df077a007c11d89fb05c210bc36287330a56011c050847480b30b7c1de842f02b2098c05080ed08e900e64fc82d90142089c1de811b0d8a26fc45c83af13d2129c1098a1d00b228cc0e8401f803e161c1708a05117200e46a086c51ba21ccc65c863b0b9615dc3ac80ad01f2258c2a681270202110207cca03174615e46208c4903a60f840d8898f0b8e28144dd86c50692161c399864901ae08ec0aa80311c42369c4fd8c2d0dee139c04a8d490bda147414584ed00c61cfc13b826f1072107c3f584af1d06004c0fc86ab0bd20272056c587140a26ec45c86c511321e042a283af0a4a208c10f401f85c218b465c803913f627e405083bd04761ccc502815505c226ec6a086c51ba20d2400f8a0513761b141a489f901420ef408d83550595007e50182df003e01cc31c80ad1c42280c2568da70996364c5d18579185a0b040d8898f1aaa234c4d28db31b9220e43f583e10b8e10ec2fa84ed140a26ec362834913f202841de887b0f260b7c1aa89fb0dee2ee401888b9191e001c399894f06fe25bc3d786230faa31043ff84cd053e166c1a08d4912e61574137825b083e0d2c25783d3045d02b64fc825d05c21ccc11d817314c2115a031c2df0772148c31b8904807300e40f58a048073001c170802508d6281445c89bb00c602b428084eb0c4a258c3bb8859024e00e404e85bf0cee1c743e284f880c70d344fd82ef14060b7c4fc823b0e6628140aa82e1137622e4012846b0976275c47786bf0da6018c49880dd03ae155404e80fb0072058445683d7121613040ad8793115203e2177c63105c30b844fc823b140e12ec5028587140e0bdc39988b7129e1f541778a051396237a177c68b14050b8611d8a0703c225b2165c31b0d8d0a8e36188b0852727e41898a2481af161c06980d684ef369c30682771b650a2e6d385f90bea36cc2568d9101d109de30c82930c35096e4fc83bd0142097450e825b04261702138c09906c61f0a113c25d089e1882044c3a905be0d9c0dd81b703ee0224113426984260f3211dc79d1409046e17b82fb023505963ff890b1202059411d424586a6292a0bbc3450ffe0f444d840ff81fe21d2023c3e50aee15d412c8177008d089e1af81d083e307c41b481ae83db0a8c06181ec8447281c36283ec83d7281c4eb84a883a71fd416041bf8c22025a0c0cd411256138430d41318ab6107a086ca031b2612b447340f7821a03dc3e840f98c261e8a063c223044e06a2001c00300aa031a001c0f9000e000c3d782f70e66074c2db81810d8a0ce4098875e83031ccc2bb4131940a11144a488f109ad03e607c80550262084c2c381808263000c399857681f3001c24c86c514060bac2314007800e0154063c58704260602003c0030e6607ac0df80030e66001c50386c50aed001e0f58007113203e42b080030e6601540e9849b05ee16dc06382450a2615dc362889d0d3a1ca421c80010eea10445028617088a25b42f088ad0292034c2f3813108a9031e39988990ac21a8c4fd80c70cba185a063c17505ee1ccc4fc818101f6031c0b0869d0aed09161f189f883d71e7450241bf897609cc2bb41ad848a09a2003c055000e161c1098180800f001c50386c500061ccc2bb400780aa001c10985870301001e50182e3093606fc5028007097606b42898a9b03d6078c36286c30d3a227435d87290ca20f9c3bb865712de16842088a4d01ad07ae00187330aed06b60df84bb0e66280c171800300aa27e40c080c70192058434e85768067278416a40078936280c17181bf09761ccc0018a0502aa07ac0ca843500aa1464258803306ce001c0d641eb897627e40b980c70192058434e8576837f1e74502418193f20ef40f54155830205d40aa4033940a1ccc4fd850112c618942818033037e09c43be89130faa163429b42718e6609c448f41ad8e6615da081c5a31b3503ee15b871708fe032428283d90b7102e66248662800f253c45b879d0faa0bac00182ad0172001c28983e707d2227438487770206)) (q (ReplayFast.packedGroup 6 0x21404f8045053203f212fc9150dcd096e501831b0229095e4fc83e907ce26620c6ca0311321e044a786af0fb60c140c687e508c9094644c88c11186073c049c8b1012503ee4fc876b176e2e8c641808901f5061661680b518f606141a7409b9c520932011c9fb004627fc50284bb0cb2258c45b809a804709444ff8a0513f60dcc30e80231406120c50289fb06e618740118447140509464ff89fb0c5903264fc81a501420ef439d80c90a3d093671a80310df9091630e88aa8477280c4108781113226e417c88b0845f2e8c5db81ad0cbd08b62d282e4805b10cc01642278db220cc29d42258b0e1d3c28341d5876a075210fc74f0985072e0e58a5080532e8c2bc82c1029e00a461641f18cf627ea084c9fb0e6e161c457810882a331ec4f0815083d3030400541df9132157c2f3803483af109c28d41d587460e820e9c3c30a4e10fa09ace290c1204dc09a41b7833619e2002cba313f22edc00241ad974619a20d4c75b0a39048e1738e350245067650289fd0cca136a0a8c2411429009e25180a1077a0544476887b004e15ca0cdc4a70936114a0ccc78112c628c20c7c13709ba04d67278134800b1dac00241878e0a128c16f83bd01420df421f891b0a4e0a3c3fb830d1095061616a80330e4e03520bece4f1c5238e409ac1350ead05ee0dd81b7037a06e40f8414f829e0b0208ec4e30239047e71086f0823b047c08e412391d600c40914177899627da0b3c93712622402091c603024501264fc80bf0091053e3a18812823b047415e408981e21d0c04441238246393c0a782bc82bf0ad434b89f4829f16bc08e41479aaa132c2f1406b9a8201aa09dc2d30c0904de1698e3e826b1fac302400b8016174a094ce830b89049e74184fa82473a142d9411f9d0a171208ece8509f5046e467833481b7036c4ff402d894200b208ac5811405044e16882ce804300841af40b1816227fa087c2fd05e1041e3a984c882030f9c2a840b381660dea07fc45d140d03ee0ea89f8810b077c04240f989ca27fa06ec1e5027503660be89fe81ab02d409a40d1883a0942067c1e50a2d02d61608592815f06e41268257023a06b204dc96f0e55000e50280030f390226158898a810725c4332894280b31f1c336866f07e500be6a080b48007000c00f84bb0445000e00f8003005e088a001c05913f2007c3c8896f00fe000c111407f914e0f5202cc01f0446007c05f825d00fe016438b880f07ba001c0b0809b0176020c364879112de0f5202cc07f01121c5c02c8303077a1062044c07f0e2e097405f801f055a000c3c880590c260c0c04d80bb010625bc1ea408387a2229c0b380d5020d01fe03f885113f501fe03f8a0280d7352439f8d9a80b307a409b4039892a020a01bc2b5072900b612f82dc803f007c01b862c803f00e42c380d1140600dc50288b9129e01ac3d788f513f600e400f896f0e660b7c11d8175006e281402c8159094610bc3628649015e134c1d6802d0696091404c8639050e170c1e883d511fe053c254401f85be08ec381801e80d70164502823b006e12ec25488fb11fe23dc4e889cd080a00e40688a0313f605d445c89bb0d8a007c45688590eee050c30f85910ac618ec04487af0c021a6c27883f08073034450182df047627ec0ba8a0500b2128c00f89f9019e09740508263017e0ef403f81b7022a1ac423a803902260d843b4815d00d6158a068ca050f0200dc45c89bb00b21b141d788f7129e133a067c2df1431016606c803708e6016204ac3710b2101666e88c2d0f06002c4fd86f71a82036471a80370d8a007c65c823b1b4e01642ca85d3058e281401880f91406364c25682df075212fc5db8e2101f6355426585e3087617d42768095004a0f4c0f581b1131e03b46d98dc9107220d420f826f0e7e35241bf8100812b28140188e211ba203e450184ad1b4e03ec6c98cb9185a1e0c01b86c501b201644fd80ff0362263c0768db31b9220e43f5863b1a82002c2ca85d3058e132c6aa85e3087617d4276800904760b7c00f83a9097e2edc4dd8349117205d437b80070b9631044f280951a921cfc137841f095e3a0c3d780dd129e25bc47781d70c461f5421080cf139a26541f886b7014605da067c71f025214f426384ab07a20d6c42f890b073e0e5c06880cf027a101c1f2819a82031b0404a40ff8c6a036207dca0501f2280c01b86c501b208ec00f83b9055a09a44dd834913f605d415d862100c503e6502803701b20acc07c858f03f103e601b8a050f0222e441186c501b226ec1d789d1139a18ec26284f107e21b9206dc681077d036601b862d140a27e400f80bf04760ef43858a03014209743588037137627ec0ba86c506920b6408d810f097e05340db80db01b208b4035819881db35046aa84cb13b100e625d81ea806f00dc503801f047603b450288510c4a258c50182e30e520ea40f6802b018a030c1c781610cce1fec04684c100720cb2076ca07097608ea05acd490e7d02be02a851906d502763e487cb099d00de503823b006e11745014037806e08ec503801f013a000c3d78a0709be0bdc0578a070d2e104418e40af88320f441de8345100e28144e5896f07aa1e3445b894f127a135c30f85910bfe1cd444b8828813b08ec25d8a0680b3172c123403986621e8a01bc23b13f2281c00f83bd09760bdc01b88b51405) (q (ReplayFast.packedGroup 6 0x1a026c7af003e1b143ec83b7117e0154337866d043610ac1f986b70c42028c11540078f5e007c3998007004a1e44026896f1192059202ac9bb00b21f62028c7af0ce219941d8856903ae232c3618364808b011425d8a050f3901164ff8a05008a27f40288023140a173c02a89ff006a1e444b78067140a243c2e74067800e23341ea89f907a21aa4208809e80ab1e745024051804627fc00f89fd140a011633284da8087369c256821c80731ebc16b403593fe008c01a80390f56007c4fe8733061d00d601c8a050f02008c4e589ff0f7a1ccc44c8561129e045c02188b70caa035c4fc896d0069010e5028781139622642b0894f086e045c45b84cf0222209c43b403993fe28140118039008a27e41e18043055a280c17584bb08be19944a78971116e251c1518050808b00e40118a05116e253c4ff871b020e0a8c47a403980860ab450184bb004627f421a803900aa27f401180670072008c0228a0480cf007c4ff405593f227fc029873310c2007c36283850aee088421e89d50d1e1e440b3404593fe01142de40398086280c0118a0500aa27fc4fe89f904ba1ccc0aa845709760ab4175805d038200e4135870908f60f9c49040558046010c5018a0513fe12ec175833901ae21844a788b7055a01544ff89fd000e02ac502873302aa007c24681c1129e22dc450889f112a235c48d83d1085212ac04e84cf0eee295410d889d12621554324889b0b82056c218831903650156356865509361aea028c865110501363d78872806b007c4fe894f00690116337866d0d8a26ec3c44043940a1e72011c023140a12ec3ce4035916e020a019c14102dd008e50289ff0046253c24c804314061e0444c87af01de201c4028809009a010c5018899140a1e0401180450086281401187af006a280c4a787810aae1ebc44c89b905f200ca01ac2f70069013617b8689116e042c04b855f00960c6c23289ef09fe22344fc89450b0e237c4ba873c80971c945014045919e0944238829d13d5010e011849905d61b54502879c806b280c3c0894f0ebe111435a818d09ad00ce5018781063606fa011c9ff004628144a788b7033a1e743d7817505ee00cc50187811132126c34488930216025c2af831b060211942088403028a095c2c380348067010c17b8da7004627fc022819d0dee28143ce84cb1aaa00c471a8d41174615e463d81e9018212b4379868b019238841bf862d0ed6310461682471972139c64186ed058e263c0198dd10202178c4698d49005e05dc5db82770bea019c16288390ace180c47581311c9e38a412684e304c20af419985ad0b4e0b0c0268d928087008c4ff8045033a1bdc4b78a050f3a132c6aa894f006238d46a08ba30af231ec0f480c10482010c3c8896f0f3a22dc24e8787052a079c485805108b61aa424a848f0812012c3ce86a90822142c1de809e8097012c4fc829b00fe01541244043940636443c0843709d206642ab8c2d1ba2010c1608c8f070e320c64b85db0c9a178c076843b0bee021406687af129e22dc47a40cd9882139c4b2886d005e366c4438839062e180c4b689f9176e1dac2a985670b521dec4da8e4f023a09347158cb90485021649487a080a31e444b787af0f3a22dc4a78025002624a447e81f90cda19bc419852d0f1215941a088d90265011650288b7129e27fc0118d41174615e463d81e90182014464783870482176c0428da705ee0ee406689fd18821bdc1498cb90792053c3b58587131e320c2e38c9710fa35242f6851d0516036411788e9125609dc0918051019a27f4042829313fe28140798023019a27f40428a0509360ee41b380450f3903ce501831b11321e044dc844304b6157c1048587116e253c4568097104619fc37585650f6a1edc46f84fd01ee214c397812501e5048e34584610ae2280c22284811c42135c3bf87811132224c0bd82c5122a108446f827d04a630b40b680051cae048a079c1a707d501164fe849b02ea10d402284b081b327f424d82f7020a148c3d7894512dd03364ff8a05116e253c47a87ae8137161452d87b511e902166a08ba30af231ec0f480c100a20e1c2ed8241191e28140188e350046021406c8a031b2213a407989f9176e03ec3b5864d192e37442e3843b013627fc50288b7129e020c50289ff01b2280c07989f9116e0c242c38753019a1e04042894f032d026e4fe8c410dee32e40d6887d06223524074892b0bee366c443883914820c5c7108c2d0c0623ac4e98e4f0b52026a0cbc2f708c215c422284030826224c0ef867281e728143ce808512d9036604282eb0d1502164ff8a05010a280c44c843701e61092042c9ff00a2281445b8023077202144fe80d90936275445b879d0f5e25bc29781e7052a068c21a80450d1e0a6a06cc9d511b6056c14a40858de622dc4a7880d11ea04043da87b714b627e2028ca0513fe02140288a0301b105b60ba8403032d036644c89f9116e1ebc4b786e503de08943ef86b280a30144175868a81371dec04d811c813f1aa44c2843e810b0144502896d0f3901460288a050f3901464eb8a05116e27fc0ca8051010a1ebc4b781ef044a207a042ca0513fe0b6450181010de501464ff8a0505b2280c06c80c913f9013616c8a04809705d41f383e901a20bac0d2837d0a4e09740b081d5009a21541a3816c808b120c02580510e76) (ReplayFast.packedGroup 6 0x27ec16c8055140501c602c84ff13fe28141bf89fd0f5e001402381e113f2042402a80271405019e6d3810c80b300140f08a0513fe019a002c005140a1e72011c9fb0c3a0dca005c9fd04ba128c2684007917e24d2002ca050016280c00389ff0a120012005c007140e27fc002800b13762822005c007140e00144ff86d100161d340fa400b8116369c2568071099635546a08ba30af2016461682c10b2a002c63d86ed0bb6178c4fd89ff033a32e44c788d313ee17d437b8023000e00146418dd11882139c3358d49005e09dc041850910f1020e0038e35013901c60038a07000a27fc36880710e9a07d2038c007000a27fc294802300b227fc4fd82ad010603440038a07000a275c45c82df12c2024c25c80708013087c33786d101f21d3c2c389af129e275c45c80ad04be002447983f108420e043bb88d90d9a241c3f8856d0fe61792041c007000a27fc0f589f913fe001c503808313fe001c0028509004600c471a84ad0116369c5d1857900b230b41608595176e27e43b580b5038632e44c789fb059206146a08d490bda27f437b8c410bba0604371800b0bb6171c0d485f51ba220e418b86030eca001c43c89b51c9e04a4103812709c609347108e288047001c50389ff000a1b44011874d03e9008e02c89fb00460b7c042809a804727e404589ff0046001c503801f0d0627f2011c02313f227fc002874f000e281c36881f48047001404f89f913fe001c50389b9117e008c336821e815b26cc4af8710813f01646168ba3176e31ec4fc876b01aa364c6a085790582165400586ed0bb612b4003808b1b4e27ec6e889fd18820d3c4d486f71a920ae411685c70dc610ec41c85f5062e027c0178879006202a64fc876b176e2e8c65c85dd0ace169c2d68e210269027e045805900aa27ea04ec839062e00c409d89b51c9e04a4103812709c6047c7254005811627fc002801f13fa001c50389bb0d8a22e422f8533110603d400dc94f11e900166a08ba30af2016461682c10b2a002c0d885db191e022c4fd8dd113fe001c5038c7b0482320c3268c970b8e001465c887d1a9217b428e828b013a006c0038a0713fe0dfa04ec02f033a09dc37b869f10720c5c02585670622139c1bf8c40809700c471a86031b4e04c44da8e4f0252081c09384e3049a38ac0868027940e136c336866f117226e4159876f148d006e00d84b913fe001c503805913f6022c00288b9055a27f4291805d02ea10d412e8171020a08c422b8491004e05c41de85c30f9a0a241ce4027940622644dc8781033602a417c86d71056073c27b81188037001c503805913f6022c00289ff00360dfc503401b877a0ab43c2801b117227f4291805d012609740b880531406253c08287090a7226e43c084a70512056c1ab845107ae012c4bd401b911e0f2c382829105f613d41428a03003626e43c08026800b35045d1857900b230b41608595001606c42ed8c7b190619342e38c8f192e09040458da71ba227fc0038a0713f22edc3b5859710da35242f6851d051632e4474876504ee20e418b809d13f227fc0038a070106001204ecd55033a159c265813106fe27ec37b824118f6323c6168c410b6a38ac09b80310276393c0948207024e138c7258e210c1100166a08241191e2e8c02c8c2d058231ec6418c97176e27e43b5859710da35240458579036219342f68005197223a43b282770b2a002c2ed85c70a3a0a2c6e88839062e27ec00389d3026202744fe8a0709460a4402a8159140626e43c088b9081a0e24216409d9c6a00c430189b51c9e04a4103812709c609347108e28800b00144fc89ff000e020c503400581162e8c02c8c2d058231ec6418241191e325c5db89f90ed6165c4368d411a9227ec00389fd18821bdc2a98765000a27fc0038a07013a280c44c89b90f020be415981f8800b00c41208c8f17460b0463d8c83192e2edc4fc876b0b2e21b46a48579036219342f682770b2a002c2ed85c70a3a0a2c6e88839062e38d430189fd0dee310465c8005026226d47278129057a049c271824d1c4238a2019c14d006502764fe805913f635041208c8f174630b41608c7b1906325c5db89f90ed6165c4368d49011615e40d8864d0bda1bdc62085530eca09dc2ca800b0bb6171c28e828b1ba220e418b8da700aa35542b38131006232e409d84cb13f61bdc4fc876b176e090463d8c8f185a001c6a08ba30b6a38ac09b8e4f02520af409384e31c963884304405581a227f421781750a46015204dc9fd085e05d40ac870502fe026c0d28799108a073413c80fc81370284251823681270b7c4fe802d04ba05d405083bd055a017422b891b03a60f943e682890922212a045c00713fe019a042c705034a184a041c8b9129e026a038c9fd00a60f0c21a8a0302ea148c12e808b0962031c29c816b037206f40ad820b00e20a041eb832f07460e2a03fca0713aa22e44dc88251035019e50389d511720edc11381f880ab0b7c1dc805513f901664ff80070c5a281a026c2df014e0134056835880ab0a440ac83570b86127c1fe8032809b1cdc32c824506e5011650189b909dd00d661689d28047226450385350296024c3b74007800e011401189ff0e660c3a003ca05008a00d40038013004627fc4fe801f0d8a26ec3ca883303f1001e4fe802313fe011401a8007009a2812003c01f13aa)))) (q (q (ReplayFast.packedGroup 6 0xedc50341018cf6281a058c0b1140d03fe17c8a0681cf039c50340fd80261ca207dc013070503de2ac8a0681eb0c9450340f3802618f2077c327140d03ae3ae8a0681bb095450340d99212281a06bc323140d03561598a06819f004c24240cd8c5a281a064c919140d031e009892081770dfc50340b990b6281a05ac1f7140d02ce3b78a06815b004c23040a980261a32053c0130c7d027e0098228810320c4503407b91a2281a039c6d9140d01be45c8a0680cb26cc50340398dae281a013ca070db220b42994025850a2372009c01300722812009c01300ca27ec520401393fe2814039801303f60dfc4fe401380f6009c4fc8a0500ca00143c089b9063622e44ff80250976137c17b801308320f4404089970f5e253c0fc8541078e01bc4344081800a12ec26f8013140a01944dc831b13fe214c33784da80f700143158612804f001403d82f7010201ec34b8a0500ca00143c0807313720c6c01388b9097605e409c809f13de278c2a1854f06ea1e944b7813f0f9e12f2040c613010202ea04fca05004e22e4067815b02a60a5c4fe407b800a02fc2fe407380ca01ec0024063801e00440314065800a280c17584bb0c561bcc39d83e707d2018e15b85e080c3193c1df4027804e27f44ff837f1409009e03982f700c61ebc002862b144607841ee84bb0356280c17b82ff140a0c6c4a7806107ba12ec0f081ab140628143c080a7050e001431582ff129e02a418d809f13fe0adc153861302ae02b44fd81d901ba050c19d802707261c8c0328591133a24e2030c8b712a601840a18675147101ce0f083dd097606ac50182ff140a0014315831b09820564053828f1446253c3d78073116e184c34c8061084502b60ac842f09320f741fd87fb051e192a054ca05116e151a053ca0509320f742f98917140a22dc4dc894f0a8d027e462878d0165009e4fc80bf0642009a04ec449140d026e25d862b1485025e2f780ea8127078c0f08532811706ec127841b02ba191411f86f88113093c0ba82bf0be1021642d8077064d020e4d78a0680e70a341ed407188fa123c23c807b087101be4a7877e80db281c3cf850e8007000c002406785be1c0a030c8a1075201845014063856a1fda030ca050f02025a02dc5ab08a9016615089fe8007000c4ff405593f214644bf865b06e204b2029c07300b5012e4f2804a80a3369c2568458803722c400d404d80660742018c9b5140a3884018817c8097018416a4047890e215201dc03b0205010e4bc8162806b0fbc1e780b8805f01444ff402985ee057a00dc8b70035009e44289f88047089c503401f8322051a004ca071062231440d4005800a0784004400b9b4e12b43714009940a281c004800b13fa27fc39988810b12162c308812f08be03d400d400b801227fc111801e8013281400489ff000a07840134009940a1e7450180ff13fe28141bf800903c20012004cc410016281402c8a03095a369c6c984cb001235546a08ba30af231ec0f480c113fe06740a786ed0bb6178c21d85f5190638d46e8862d13f630b437b84e702a232e40c180ed005e1b8c43c809c801327fc502837f00b2280c4ff8a05000a00244fe805304ba27f43ce81e30f5e008c0d18539042e018a004ca03140a1e7407f80290012010a014c059140612b46d38d93099600246aa8d41174615e463d81e9018227e43b58bb713fe067404486ed0bb6178c21d85f519062814005879d1ba200140f18c8f0c9a07841208c9701da32e443e86e3005e20e418b804b06fe008c31680348013280c502879d01fe27fc502837f000a07844ff8a05001627e40048059140612b46d38d93174615e463d81e91a8227fc502800b0f3a32e416380c113f227f401486ed131e171c21d85f5190631043b58bb71ba200140f18c8f048208bc64b887d11d2352407487650dc620e418b804b004619ec01a40098f5e25bc0048a08801728143ce84ff13fe2814002804d08ce01540058529008e0672005ca0513fe13fc1bf805500b20ef450182df1112002c0f884fe80ab27fc02684ff000a119c502802700b232e45d1857918f6030403389fb01f6070c4c78bb713f21dac61682c9030a35040f482c70b8e35242f6851d051627fc27f8a050062013400284671ba2369c5018d93095a03a43718839062e01b402c8a0300ce27ec4ff8a0509fe0dfc02a406d833a00bc37b887906fe3104054406793fe18b427f404d80b213fc4ff8a05000a078c0ce8067077a011c037804d03ca1a1424b899912360044087806d05b2280a026ca0513fe019c00281e309fe008c01381871405008e4fd8023009a08ea033c07109fe019c021c9ff13f2132c5d1857918f607a46a08cb9058e35542f180c1033a00a4376898f11a627dc2c3876b176e28146e880591b4e00140f1837f014e0b6462089fb185a0d3c5018d930dee3524017828b095a366c13b887900860c5c0f08a050062374402c8da70151019e4ff84ff140a019c1bf8c4080cf37440388cb918f627fc0ce805913f200a46418c8f192e090443e802f0ed608bc4748567026228140188d411aaa2e8c2bc80c10dda263c4698d4904ee132c0f482c70bc627dc1458839062e00140f08587176e369c0f180a7004e27ec6168a031b26019c37b84ad1c5638840c74071855a01640ca84ff13fe281400281e306fe01c42ec891d014e) (q (ReplayFast.packedGroup 6 0x29c04282ad0782050402c8069009603440ba824f01c601ec01180db0f82148c0e881db004e00dc1bc8a1102ba21544a782010ade038424680f9008215942fd826d0fa100064ff80090042000404180ab0a250086002801d0056001400189ff055e2814010824f03c61c4c0688435055a02341d4813d00da0cfc0fe82fb00de0f0403c8113004a0ecc1bb81f311c2032c00240258472112a010c00503c60094156808d075200241278523007e0084000808100da0bcc0e68699138218a404b858707a20852010c005007201cc2c880830d02062c2d580b4803b00140ba84350006023412789ff0042019c00e81e3007a02cc16f83b900020a240418057076100f6015813d03f60cfc1ff8800803b001401682df0772000c502802101a210d404683a9008a124451d853f013a007406180a506ba0cdc260894f0282170c070803d0116245c0e58a10808b001428880bf13fe084c0048045027a050401583070cf2148c051875300b614aa022c00505be09c400189ff0a22084c0168067077203440ba8435055a0024157824f014a0114002817513fe0024291806100bd011619f83f9051219e41ab820f062a06d44a5875307fe1a1c0174037815e0012013c005140602341d4812b021a0722012c005017a20fc17682e905f60fe4002806d055500560f181b707f1002602a8a05000a27e4013825904ba27f40048005017e144400a80c7008900264fd80bf0a22002401b873308be013a004c00513f202fc00485111406012c013824f0f02019401281dd027a012404780e50b3e0362024c0050ec227e451a83c3009206240ff81d1040a0a0c029835105f60dbc2b94025800a27e405e8027146a0f0c127862b017e144450182ad050a009415580e5051219e410182110389013e2bb80458b16280c04a804e801300144fc80bf0a2227e4013825d13fa0964501804b00de1e0444c80d9008a032403e868110ba0022036c06d000901f600285b10b3215fa027c0051406012c2cc859d0ef1009e00289f9017e009c501851100a9009e0028a05009627e405f805500ca0ab40b980a1009e1ac403e89fd01be07642cf80270bd6024203ec00513f202fc050802501be1ac201ac03501e231043278c2c803b029c04d87c28033001400c801d005d005e4ff807d01ba033c0444011800a004400b82b50e7100f6002824b038e048401e40e78ef600c200ac9ff0e6e193c2bf400f801e0052013c00f004d038e007833c813f003c04f40d5801e0352070c00f01ed02ee00780ba819b003c0664085801e0212036c00f00d9037600781088063003c0184009801e0022003c00f000d0116007804480ff003c03f4023801e008a06cc00f0209035e007810281a7003c08040cf801e232450340b1801e02c2064c00f01fd031e00780e6818b003c07b40c3801e03d205cc00f01dd02de007862680f7003c03d40b5801e03aa059c00f01b902b600785308153003c06b40a7801e02e204ec00f0169025600780b28113003c2294083801e0272040c00f010101f6007838c80e7003c039406f801e20da034c00f01050196007806e80b3003c032404b801e20f201cc00f007100de0078272805f27ec31c80888027310401a89fb185a27f462086f70095003e02a84bb000a0bdc38180050976003c00980c5056e27fc1fb85fd07a2010a015c2af05e900a66d386f50dc5005641e8026801b003400a84bb140a000c4ff80bb13f9005600189fd13fe19944bc83f50a29003600a800d05ee27fc00189fd0cca25e40f0849b019d0056006800313fe041c4fe400d93fe00341398003005227f44fc87530056280c06a82db0b220162006c00505ee03f401783d110be106400680150822029a017c9ff0052000c0214029805e001405f856b056e1ecc01b802b1406226400189fd00d225fc3c880b70052034c317811b01e500a600189fd0f6625fc3c880b70056280c1828029140a023c0a44069805600bc00280bf0ad60adc01b83bd05ee280c44c89e3093603f434b8029089a03cc502861301f61aec03e808f01c60384467840f08021e040a4820d00d100be00189fd13fe02ec502402b93fe000c4fe86650056036400283a905be00bc25f8213057627e2017c9ff00060014152870b07a2010a015c02b000600bc4fe402b812a0bac00284bb00c627fc00189fd12fe00ac00284bb0752278a015c9f90a321d4c24d80fd03da00ac1e8838f01860f5433e81610f260d4c06383150f45025650282eb000a12ec1d489ff000627f410986cb07361ecc1e8845f012a278c4fc409593fe000c04a89fc80eb323c03a4055940a1e72021c9fd0f5e27e4021875305b6015204fca0302820d2c05c8a570d25015e45d805680e31114052404d922e013202fc24f03762682007c00f056e004a01ec23900bd003e009809f13f6001425d800d001e031401e8955140a280c3c082f707ee0e6421183bb075627ec0ba824f03c202b40548071088a233c42a819312ae26f204fc09f056e004a04fc4bb05ee126c04f8a0507ce00141f48a4d0332280a014c0fd00520012021c9fd0cca010a003c007140d022604489fa810b03240428a068137126c1a48a0680f701ec2454013800a0bdc009809a821f277c0e2410d85d20fe2085cc4113fa000c63d82328213275c5034107901a281a022c045140d041608a8a068207) (ReplayFast.packedGroup 4 0x194004895702d2005450280650002280c03f80030f02012c156895707fe151c00e804c801300140048005002a12cc01682af0772000c0008a031482281400b804b02ea10d4156802105f60a14049813d03f6054c00d8005037600fc0ba824f03f60ffc3f7401b87fe00bc2b18283033e068411a82cc801300542598a050002280c4ff800f00fe00b41dc8a41000605d40108009049e00bc1418357035e158c2b780d50286010434080a90e92086200ac005140a000450189ff001e0ab40108a1f016e00e400d4003800a026400182af0002280c502807f00ca1e04025801511c6253c4494021800a000c0008a03140a0abc1278021047a021c04c807f00ca0054087402180aa00045018a050f02012c29182ad00fe019401089570a8e245c01981d108060072010c0051ba200045018055140a000c157807f1b4e18ac7108cb918f6042c52082470dda263c0c8801700ea177c616852302ea0ab46208d910dee093c13d802f0dea2914276801d108a38d4010805d176e35044f280e9062200a401d88391b5e039a010c005055e18ac02a82ad0002280c502807f003a0a1420682a8803b001414183b9055e07ec142802b06ae01dc13f400180aa28140328005000627fc00485870752281400e8001015a0abc22280a5027a0bcc05c84c1011a))) (q (ReplayFast.packedGroup 3 0x108c30982df00c600441fc800b13fa054c066841113da27ea005c9ff0175000e4ff80150cb227fc50280bb0012001402a800b13f60a9c1ef8a030e0a1a6416f87f709820a3c50284a3075227f42f9894f00ca245c456800300e1002e4ff80150cb200144ff8dd1001a00045018017197202fc5db83cf0182005401a86ed131e364c076800b003e12b46d38a4510720c5c71a80310cca0144009806a802f27fc0718a0500ca035c01181f8802b281426d400d98f60026000800c800700140a18a05018a216426080b8800328144ff800113fa02ea000c00113f6034a000c055000a00045018a050f02012c5208175049e) (q (ReplayFast.packedGroup 2 0x3c4b780d5000d00064ff80010012001400689fb140a019402a800b0966280c00182a507520b7c1ad83a50e160eec0468043129e101420b8019013e158c02380a4801b27fc0028a0300aa000c152800d13f2194c01c8737139d00364ff8a050cb202c44ff86328017281400289ff00aa18ac0018a030752) (ReplayFast.packedGroup 0 0x8a0513fe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008800400a0000000000020000000000000100880100004a0000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008800400a0000000000020000000000000100880100004a0000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008800400a0000000000020000000000000100880100004a0000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 55, 58, 76, 87, 91, 100, 157, 205, 207, 218, 231, 235, 250] 0x40008800400a0000000000020000000000000100880100004a0000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1c234467891)) (.fork (leaf 0x1b617c2d84b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xee19c1b827)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1e61ec39853) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xd2d9e33a)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c237c6789f)) (.fork (leaf 0x1ce19c23827) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb2d5e2ba)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14624c41803) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12a8a4)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x10915f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ee1dc33837) (leaf 0x146685286))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe05b924c)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d239c63867)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc357f2fc)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1a228448889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xfbdf025c)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 0 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1742d84d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xee19c2b847)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1121ef)) (.fork (leaf 0x1ea1d439835) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12589a)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3a4728a5)) (.fork (leaf 0xf61bc3686b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xbbd702de)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44688b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xf3de0258)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1a433863) (leaf 0x11762744c))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1be35c678c7)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xf61cc3585b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe65c5250)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1d239464869)) (.fork (leaf 0x108a0f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xcad8e240)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2644b893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1308b0)) (leaf 0x1de37c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 15 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ae35469893)) (.fork (leaf 0x1b616c2581b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17a2744681d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13d673282))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xd65a5348)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xe21a433849) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb6d66234)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x10ea1b)) (.fork (leaf 0x1922a444809) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x12b8a6)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe61ac33863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x17a2ec568ab)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfa1b42682d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc758723e)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x19222424809)) (.fork (leaf 0x16a2744a893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xfedf625e)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea35469855)) (.fork (leaf 0x1ba1742a81d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xee1cc33863)) (.fork (leaf 0x1be2fc4f897) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3d479873)) (.fork (leaf 0xee1cc33857) (leaf 0x1438d6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13c848))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xbfd782ee)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x6704e)) (.fork (leaf 0x19e27c4788b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf7de825a)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba36c6a8d3)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x129822)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d632c5586b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xced96242)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1422644b889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x103e00260)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c48851)) (.fork (leaf 0x1b616c2984b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x760d419823) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13be70280))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xd4da2246)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be36c6789f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb4d62234)) (leaf 0x10d1a7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1141f7)) (.fork (leaf 0x15224444809) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee5d5254)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1021842e859) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1be35c4f897)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfa1ec3986b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xda14426845) (leaf 0x12781e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1b43582d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x11f80e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x18620c21803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfcdf23e2)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 1 3 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0xfa1742a84d) (leaf 0x10e615266))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xee1cc2b853)) (.fork (leaf 0x14227c4781f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023c4778d1)) (.fork (leaf 0xf21dc39837) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd212422809) (leaf 0xdc5b124a)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da394628a5)) (.fork (leaf 0x1d61b43582b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xbdd742e6)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x87)) (.fork (leaf 0x10f18d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf5de4258)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xde1a433847) (leaf 0x13783e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba36c668cb)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xe75c7250)) (leaf 0x1ca31461845)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1da3ac658ab)) (.fork (leaf 0xee1d439863) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x121892)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ae27c4b893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e6354698c3)) (.fork (leaf 0xc21742d81d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1722d41c835)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de3ac7386f)) (.fork (leaf 0xf21d439835) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd85a9248)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023846e8d1)) (.fork (leaf 0x1d21e434867) (leaf 0x125643274))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb8d6a236)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xf1ddc256)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe619c31823) (leaf 0x13683c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x17e2ec5b8b3)) (leaf 0x1c22844f891))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfe1ec3983b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe45c1380)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1d239c728a9)) (.fork (leaf 0xde1ac3382f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x120810)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xda1341680d)) (.fork (leaf 0x16a2744c895) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xffdf825e)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 18 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 14 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be35c698c7)) (.fork (leaf 0xbe16c2b81f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x720d412815) (leaf 0x2023f44087d)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3cc698b3)) (.fork (leaf 0xfe1dc33837) (leaf 0x145683286))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdf5b724c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1de3a473867)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x11e80c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x610a212422843084)) (.fork (leaf 0x12223c46889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12e8ac)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ce19c31847) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb0d5a2b2)) (leaf 0x3482d0560a814a28842024))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x20220438841) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xea5cd252)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd0d9a244)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7a0d416825)) (.fork (leaf 0x1b22844c889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x105603262)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 0 2 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e234467891)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1e61cc31853) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x123896)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x139842))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11a804)) (leaf 0x34c3985b0ae15029c43026))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x18628c41803) (leaf 0x148860))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xed5d3254)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235c4c859)) (.fork (leaf 0x10c15f) (leaf 0x1358ba))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1ba3544e895)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021e43a869) (leaf 0x144858))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xe0dba24c)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee39c63867)) (.fork (leaf 0xe21b43582d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xc4581300)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12620c09803)) (.fork (leaf 0x1a625449883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xfc5f13e0)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e635c698c3)) (.fork (leaf 0xc21742a84d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2844f88f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x114a27)) (.fork (leaf 0xfa1d42a835) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xa212422809) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1d61b435863) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xbcd722e2)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x85)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf4de2258)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xd219c31827) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee39c6b8c7)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23dc798e7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe6dc6250)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3b4758ab)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13666527e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xcbd9031e)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1025fd260)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 7 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xce12423843) (leaf 0x124898)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf21a433849) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb7d68236)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x15623445883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf0dda256)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xd619c31823) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x17a2ec5a8b3)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe3dc037e)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f23a4738e5)) (.fork (leaf 0xe21bc3582f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc7d8830e)) (leaf 0x3642e85b0b416628849032))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xff5f725e)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 14 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 6 6 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 22 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3544a855)) (.fork (leaf 0xc217c2b81f) (leaf 0x110619430))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x2023c440871)) (.fork (leaf 0x17e27c4781f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3cc69873)) (.fork (leaf 0xee1cc2b837) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd613425843) (leaf 0x12689c)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1d61ec35863) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xc0d7a2f2)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x79072)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xf8dea25a)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1be36c6b8d3)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021fc3d83f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe95cb252)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61d439863) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x122814)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1422741081d)) (.fork (leaf 0x1422644a889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0x131832)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 16 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ae354698c3)) (.fork (leaf 0x1b616c2981b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1622b41882d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x141852))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd5da4246)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb5d64234)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15226444809) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xeedd63aa)) (leaf 0x1111c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be36c6985b)) (.fork (leaf 0x10218428821) (leaf 0x11462126a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ea3945a8a5)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x148689510))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1da1b43584d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xc658523e)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1322240c809)) (.fork (leaf 0x16a2644a893) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12f8ae)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 17 7 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b235469855)) (.fork (leaf 0x1ba1742a84d) (leaf 0x134838))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x20238440861)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023c4748b1)) (.fork (leaf 0xfe1dc39867) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdcdb224a)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf61bc3584b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11d88a)) (leaf 0x17a2b45288d))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x5702e)) (.fork (leaf 0x19e2444788b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12d8aa)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xee1bc33863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1be36c678cb)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x10a17b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe7dc8250)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1da3ac5586b)) (.fork (leaf 0xf61d439863) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xcdd94242)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1035ff260)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1742d855) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x20230440841)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfa1d439835) (leaf 0x1428d4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd95ab248)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1d21a433829) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb9d6c236)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x15a2744688b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12c828)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe61ac31823) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da394668c5)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23d4728b5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1288a0)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1bc3382f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc9d8c240)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7a0d40e815)) (.fork (leaf 0x1aa2d44e895) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1005f93f0)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 7 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ae34c63857)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e634c59873)) (.fork (leaf 0xee19c2b837) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xdfdb824c)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc2d7e23c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x640a813024043084)) (.fork (leaf 0x1a224447889) (leaf 0x14c868))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xfb5ef25c)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11e635270))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xb1d5c2b6)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14622c41803) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xeb5cf252)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf61cc31833) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd1d9c244)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2844e895) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x105e04406)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c234467851)) (.fork (leaf 0xf617c2d81b) (leaf 0x107607262))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x620bc1682b)) (.fork (leaf 0x1422744681d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61ec39833) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x123816)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb355f2bc)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x18624c41803) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xecdd2254)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b235c64859)) (.fork (leaf 0x10aa13) (leaf 0x13583a))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x17a2d44e895)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x146685508))) (.fork (.fork (leaf 0xda13425845) (leaf 0xe05b9370)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3bc73867)) (.fork (leaf 0xe21b43584d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc3d802fe)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x11620c05803)) (.fork (leaf 0x340580a012223846010) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xfbdf03de)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 0 7 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b635c69853)) (.fork (leaf 0xba16c2681d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xda1ac2684b)) (.fork (leaf 0x17e2844f897) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1131ef)) (.fork (leaf 0xf21d42a835) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13b846))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xbc5712e0)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x5)) (.fork (leaf 0x19a2744888d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xea15422815) (leaf 0xf45e1258)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23746d89d)) (.fork (leaf 0xd219c31847) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1de39c678c7)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf61cc3583b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe65c5388)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1d239454869)) (.fork (leaf 0x1021c437869) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xcb58f240)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xea1541a815)) (.fork (leaf 0x16e27c4c897) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x101dfc260)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 7 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe60d419813) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ba2744681d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13de74282))) (.fork (.fork (leaf 0xae12423843) (leaf 0x124818)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1d21c434867) (leaf 0x13a844))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x11b806)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x110a1f)) (.fork (leaf 0x11e23445883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf05d9256)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xd619c31843) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac568ab)) (leaf 0x1c22844f899))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe35bf37c)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1da1b42682d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc758730c)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2744a893) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfedf63ea)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 18 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba35462855)) (.fork (leaf 0xc217c2d857) (leaf 0x110619268))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xf61cc35863)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc698b3)) (.fork (leaf 0xee1cc33837) (leaf 0x144681286))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12681c)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc05792f0)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x73066)) (.fork (leaf 0x19e27c4780f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf85e925a)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23746a89d)) (.fork (leaf 0xee19c31827) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1298a2)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xea1cc31833) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xcf597242)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xf616c1d81b)) (.fork (leaf 0x1b22644b889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x103e003fe)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1b61ec2d853) (leaf 0x10960b414))) (.fork (.fork (leaf 0x760d419813) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17a2744a81d) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13be704de))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd55a3246)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb5563234)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x19224444809) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xee5d53a8)) (leaf 0x38c3986b0ce19031c43046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021842c851) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da394568a5)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfa1ec3985b) (leaf 0x148689288))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xda1ac2682d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11f88e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x12222408809)) (.fork (leaf 0x13a2644a893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12f82e)) (leaf 0x1ba3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 17 6 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e636c69893)) (.fork (leaf 0xba1542681d) (leaf 0x10e615428))) (.fork (.fork (leaf 0xea0d419825) (leaf 0xf61cc2d853)) (.fork (leaf 0x1be2fc5089f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023c4768e9)) (.fork (leaf 0xf21dc2b837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdc5b1360)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1d61bc35863) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11d80a)) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x4e01c)) (.fork (leaf 0x13e2444788b) (leaf 0x14b866))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12d82a)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1378be))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3ac668cb)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x104a07) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe75c738c)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13766727e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcd593242)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xee15c1b817)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x102dfe3fa)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 8 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e635469893)) (.fork (leaf 0xba16c2a84d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xfa1d439855) (leaf 0x13f677282))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd8daa248)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023846e8a1)) (.fork (leaf 0x1d21a433849) (leaf 0x125643484))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb956b236)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13a2444688b) (leaf 0x14a864))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xf25dd256)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xe61ac31843) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3cc5b8b3)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14585a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x128820)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x120890)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1aa2744c895) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xffdf83ee)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe17c2d81f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x2023fc4087f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfe1dc2b837) (leaf 0x145683504))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdf5b736c)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x11e88c)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x2402803004003004)) (.fork (leaf 0x14224447889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xfadee25c)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1ce19c31827) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb155b2b4)) (leaf 0x1131a5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x12622c41803) (leaf 0x1478de))) (.fork (.fork (leaf 0xb615429843) (leaf 0xeadce252)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1e61dc39863) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xd159b244)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x15a29416825)) (.fork (leaf 0x17a2844e895) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x105e04262)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 17 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e234467851)) (.fork (leaf 0x1b617c2d81b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17a2844e81d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1e61cc31833) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd45a1246)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1398c2))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xb4561234)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x112a23)) (.fork (leaf 0x13224444809) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xeddd4254)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c23646a899)) (.fork (leaf 0x1021842f851) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x17e2dc4f897)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021e42c839) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xe0dba372)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xfa1b43584d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc4d82302)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x14620c11803)) (.fork (leaf 0x1a625c49883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfcdf225c)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 1 2 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e635c69893)) (.fork (leaf 0xc21742a81d) (leaf 0x10de14426))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0xea1cc2a853)) (.fork (leaf 0x1be2844f88f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023c4778e9)) (.fork (leaf 0xf21dc39857) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1d61ec3686b) (leaf 0x128649276))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xbd5732e4)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x7)) (.fork (leaf 0x10e18d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf55e3258)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ce1a433863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1a233c668cb)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe6dc638a)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1de3b47586b)) (.fork (leaf 0xf61dc3a873) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x121812)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xbe15c0f817)) (.fork (leaf 0x16e27c4b893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1025fd3f8)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b635469893)) (.fork (leaf 0xc21742d84d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xf61cc1d833)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de3ac738cf)) (.fork (leaf 0xf21d439855) (leaf 0x13e675282))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd7da8248)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023846e8d9)) (.fork (leaf 0xf21a433829) (leaf 0x124e42274))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb8569236)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023f4768dd)) (.fork (leaf 0x15623c45883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xf15db256)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe619c31843) (leaf 0x115623444))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822844f891))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe45c124e)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d239c728c9)) (.fork (leaf 0xe21bc3382f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc8589310)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a25449815) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xff5f73ec)) (leaf 0x1de344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe17c2d857) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x2023e440879)) (.fork (leaf 0x1be27c4781f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1ee1dc39837) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdedb624c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1d61ac3184b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xc157b2f4)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x2102202402803004)) (.fork (leaf 0x11018f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf95eb25a)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746a89d)) (.fork (leaf 0xce18c23827) (leaf 0x138840))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe9dcc252)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf61dc39853) (leaf 0x140850))) (.fork (.fork (leaf 0x10210418821) (leaf 0x122894)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x14227c1081f)) (.fork (leaf 0x1722844c889) (leaf 0x151872))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1318b2)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x720dc1a833)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1418d2))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd5da4346)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be35c6789f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb6565234)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x19226444809) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12b826)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1b634c6585b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x114621440))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ee39c5b8a7)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe2dbe37a)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xe21b42682d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc6d8623e)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x15222414809)) (.fork (leaf 0x1aa2644a893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfe5f525e)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1aa34c62855)) (.fork (leaf 0xfa1742a81d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xde1ac33863)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3d4798d3)) (.fork (leaf 0xfe1dc39857) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdcdb2362)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf61bc3582b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xbf57723a)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x5d03a)) (.fork (leaf 0x19e27c4888f) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf75e725a)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3746d89d)) (.fork (leaf 0xde19c31847) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1de3ac678cb)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1021f43d875) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe7dc838e)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1de3ac5586b)) (.fork (leaf 0xf61d439833) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x10ca17) (leaf 0xce595242)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x13225c4a889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1035ff3fc)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xba16c2a81d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0xba15426845)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0xea1cc2a835) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd9dac248)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3a4728c5)) (.fork (leaf 0xde1b435863) (leaf 0x126645274))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xba56d236)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x19a2744688b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12c8a8)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde1a433863) (leaf 0x11762726c))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3946a8c5)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe5dc4250)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1f23a472869)) (.fork (leaf 0x1de1bc3382f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xca58d240)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xba1540e815)) (.fork (leaf 0x13e2644b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x130830)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 15 3 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee35c69857)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ee1dc33857) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdfdb836e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3a473867)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xc357f23c)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14224446889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xfb5ef3dc)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1ce1bc33847) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xb255d2b8)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x18622c41803) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12a824)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1e61ec39863) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xd259d338)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xde19c17827)) (.fork (leaf 0x17a2844e88d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x106605262)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x406e3f689b0a03326ac809842b1ede405e1868354a02b0dfc1bd8f6ea02726ac215901180fe03ca807c38307023dba7e5c80b1f95403671a8e449f7b3ef4648500b9f7a323a804cfbd1919401e7de8c8aa00b3ef46444fb19f622ea2801cfb1174d40067d88ba49fff3ec45d14ffd9f622e827cfcf9f17353fee7cf8b989ff33e7c5cb4ff79f3e2e527facf9f17253e8e7d18b7c9fe73e8c5bd4ff19f462de27f7cfa316ed3fb67d18b749fd73ecc5b64fa19f422c727f4cfa116353f9e7d08b189fcb3e8458b4fad9f5a2bf27d3cfa715d93f8e7d38aea9f533ea456f4f9d9f522b727cccacf1f323e745604fe19f322af27efc9a90f153f764d286789fb726a42da4fd9934a16927ebc9a7009d3f564298a6d10ad3f4e4ad85dd0db93f464d989751f9f1e1c4634fcd903e3f2e44188509f930e247b74fc78cae19644e04fc58ed6235c4584fc39ef2175440b85c89f83328c6528fbf8f1226c27decc851efa321a7ddc1d713593ee648b89b09f6f01fc03a4f9386aa39dc1ae4f9595ea022c57b4fa396e23dec5b94f9f971e2e447cdc16113593e5e5bf89fb17013e965d58bad1f5706544d64fb1973a3e0c5cf4fb596ba2d6c59989f516693ece5908fb31f5e3e845ab8fb5161a2c745968fb31f423eb45ab8fb516b22d045a18b33166a2ca458d8fb116153ed65a48b0313d22c127d9cfb31f6a3e8458f8faf16223eac5808fa715e63e947cb8f9b1f3e3e8c7ca8f931c8639045414f939f262a427cacf95153d3e8e7d18aa89f3f3e7c55b4f9b9f362b1a7cbcf9715ad3e967d28ae49f6b2c845984fb39f423ebc7d68b45168e2ccc59a8b21165a2c745878fb195fa2bd44f08af69f333e645558f7715593e667cc8aae9f432c4c7c08b149f5f3eb47d58afe9f5b3eb47d78fa11f3a3e645688ad315962afc5608abb155e3c4c5564faf9f522b827d6cfa715dd3eae7d58fa91f4a2b8a7d5cfa715e13ea656c8f7f15b53e9e5738f7915d13e967cb8fa115a93e5e7cd8f9715893e6e7cf8f9b15693e7e7d18f9f154d3e8e7d18fa51c8238fc5404fa59f262a3a7d1cf9515393e867cb8f9d15853e5e7cd8f9715653e6e7cf8f9b15493e7e7cf8fa11c7e38f453f4fa19f262a327cfcf9515353e767cb8f9915613e5e7cd8f9715453e6e7cd8f9d1c7a38ec53e4f9d9f262a2a7cdcf9515313e667cb8aa11f323e6c71c8e3714f13e6e7c98a869f333e5454a4f979f2e3e6471d8e3914f53e667c98a889f2f2a5c7cac9a715253e4e4d18a849f23002451d800a9f1f002451c800a9f1b002451b800a9f17002451a800a9f130024516800a9f0f002450e800a9f0b00144e880069f0700144e780069f0300144e680069eff00144e580069efb00044e480029ef700044e380029ef300044e280029eef00044e180029eeb26a44d289bc9ee7269c4d189ba9ee326944d489b89edf268c4d389b69edb267c0054f6b933a002a7b4c99900153d9e4cb800a9ecb26540054f63931a002a7b0c98b00153d7e496800a9ebb24ac0054f5b9252002a7acc92700153d5e44d800a9eab22640054f53912e002a7a8c797000d3d3e3ca80069e9b1e4c0034f4b8f22001a7a4c78f000d3d1e3af80029e8b1d740014f438eb6000a7a0c75700153cfe3aa800a9e7b1d4c0054f3b8d22001a79cc68f000d3cde34680069e6b19a40014f338cce000a798c5f9000d3cbe2fb80069e5b17d40034f2b8be6001a794c5f1000d3c9e2f780069e4b171c0014f238b8a000a790c5c1000d3c7e2df80069e3b16f40034f1b8b76001a78cc5b9000d3c5e2cb80029e2b16540014f138b26000a788c0070b220012787c0070b1e0012786c0070b1a0012785c0070b160012784c0070b120012783c0070b0e0012782c0030b0a0002781c0030b060002780c0030b02000277fc0030afe000277ec0030afa000277dc0030af6000277cc0090af2002a77bc57500113bd62b980089de715bc0044ef18a8e0022777c54500113bb627180089dd711340044ee988960022773c44900113b9622380089dc70cbc0024ee1865a001276fc32b00093b7619480049db70c9c0024ed9864a001276bc32300093b5619080049da70c7c0024ed1863a0012767c30500013b3618180009d970c040004ec985fe0002763c2fd00013b1617d80009d870bdc0044ec185ea002275fc2f300113af617880089d7705d40024eb982e6001275bc17100093ad60b780049d6705b40024eb182d60012757c16900093ab60b380049d5705940024ea982c60012753c14100013a9609f80009d4704f40004ea18276000274fc13900013a7609b80009d3702d40024e998166001274bc0b100093a5605780049d2702b40024e9181560012747c0a900093a3605380049d1702940024e8981460012743c07300013a1603880009d0701bc0004e8180da000273fc06b000139f603380049cf701940024e7980c6001273bc061000939d602f80049ce701740024e7180b60012737c059000939b602b80049cd701540024e69805e0002733c02d0001399601580009cc700a40004e61804e000272fc025000139760028023000d396e0028021000d3966002801f000d395e002801d000d3956002801b000d394e0028019000d394600080170005393e00080150005393600080130005392e000801100053926000800f0005391e000800d0005) (ReplayFast.packedGroup 6 0x471e61d8c3d185a30bc6108a1b1831471667b87fb19f1470e4d580f313da03c28e0c15f09153a761ae89d506b13a7e74f8e9d1f7546fe8188514a37b14f404b8264a377240c8b151b9a09246de1b8841b076146d620f843120be3f528d9c0d30aca0ad28d8c1df135946be4a9894f138146b62eb85d11356107c07951aba066215a81ad035136946a629e8264a34f09cc13651a5935e062415d82b0a3471a5c34f8f70a34326442d3519f8e9e0b844d7519d935e0b0486a519b844608847b74f998bda18ea854d0a913693ece0c490d49fd7053416581be9fd31a843518f709f43121c4d94fa39eee16627cfc81710263dc27d8c3d707a626fa7cbc85514e221428cbd1971f2e3ec47cf8ff3171a3e8c7d08b211fd22ca47f58fb516793e867f58fb51f422d045aa8fb316dd3e5e7d28bb6a32f2f245e391971f2e2ee28cbcff317123fec8018fa99f4a2ed27f9cff31f523e9c5aa91971f422d0a7d4cb6b1f4e2d445a48b6916ba27dc5ad4fa7a32e2cfc59091999fce2c928cbcfe71fd22caa7f3cfe7232e46647d38fa9232a3e628cccf9515f5465e8bd8b08a32b26c456485b31595464e63b8f8718f146466588f851965463e65f87bb198146366bc90ad1af5462e6ec84d31bb53eb670291351c0546267128f8f1c4d3ebe7168f911c5d3e867f48b2f1f4245ec7d78b0c9fd33fa48c48f951f5946268bd8b0a9f4b2eac7d289af0d4a2eb27e0cca51f8226cc18d8ca2a30f09dc0438258a30b417c7b887ad10a1460e4d684d922fe41248c0c15503ca077a8bfc9ad03d2012c823517d936a41fc82f893ea2f72c0c0508b04a2f333c46838ce119d545de0408074a2eb0dcc18683b0a2e726d44a38949105241fa8b8c9ad03ae3aac0ed516f9eea3e047b9516d936a255c35c8946a2d726d440a912ca2d31ecc839516790ea21c44e0516593621fc43f58f4b0b5e3dd28afc7fd22bd458e47b8a6f11e945862ec86dca2bf20047ba515d8b3a16628adc81b0ba617228accf9b01421bcc13251579b7a124c6df51559162297c4595153a2a21c1483851518e121c3481c514f86de0d947b9514d89a63e4a8a5c26d04ca025c7b9828104fa26fa8a4c03f06de0d5a8a3c53d2286451688680971ee5450e0ab910ea28326d449f8a73128d3f261c28fc8a27f143c4da513d936a25d449f513b878a3b541e551398312132c0e051379f561a744d7513592b214844da51338c7a3ca4898c6491ee944be10082031edd44b64aa8948a2573b4c7b951298986131c4df51278c3a26aa892c9e304b5448e0bf9121829607940e2511f84ea052c12e511da0523dcc01e80fca237148c13c8258a23305741324f69840601d27a0c7af0f6a3dc27abcf571e823da44e05117818203147b7511588ba116c7b75113898a13244df4f298c7a3ca431d511183da26b2887c27504d94436132826b1d5a442e13b8f72a2131cdc39d89ab0856441e04480f2a20b198c33289c0a207236446a88d311ae3dd432f8661138144066de88db1b7d43fe12b89dd04b543f64d782e321f705ec82550f9891a27fc24350f790f6221c4e0508f8a6a423a87ac82b10a1417e415905ea1e726bc34a86d10e4143c63d18f70a1df382c2a18e0ca1db20ac42950eb935e1d243658724a1d31cdc39050e7908a210c7ba50e593fa0772871c29b0e49438683b893ea1bf2f945fd50dd985a09ec61750db8c96193485550d99112217286bca410c8542064b49080a0c7172c83150b390da42ca86ac2ab135d434e4d6907513fe411a868c8c914c62332867c695219b19c43354f279e4e3cb431f50cb9bda3e2c6f750b790da42da864ca1505553d467958f50a0f326bc16e9078a18f35141ed8d46a18b0dd428650c386ea143a860cd1b1a5942fe6c28f891b0d42c670790b0a17b114428450bb944e144285cc9b30f06429a85bc79d20e542d639289aea1671e7442a508da11a3862858d08d1c2d42be46a88d3138142b644a89b0a15725bc4b289c0a153144c5098508a14f232c4d950a59052421a851c9af055a284483250a1935a11ec23881dca13f17ec31f509d92de1d344d0509b919626ca84cc69b11ed425e2fe863ea12b147c849c2050a1d424628f850ea11f081428a508d9c263e3470a508b90da41ca844c56710da1e7483950878da61b447b850858f4e215283bc82720ed420e302863ea10325cc4e0507f8d9e1b347b8507d8c2e26aa83dc69b11ed41e64d7821920c941de4128f70a0eb07844d6507391122152838c7f50fee27027dfcfbf136541be4b38971138141b63c087e69ea33d447ba506b82be13640f1506993621fa453387e6a0cf0ab44d75065855226ba831c82b0d9e1722830c4891442122a82fc8291ee1417636589b4a0b726bc17182b2a0b30acc4d750578a1a26d282ac9ad02be13647dd502d867640b2829c15f090541464ad8940a09f054c137504d83fe0aca825c2b3142e0ab2824c3d907aa3dca823c1db135941164a9890d1335410e7c8891d12de2682820c9b5129e259481d503f8e0640e281ec7eb14c61fba81dc947136940e63fc87f31ee940de30d89aaa06b14cc284503390ce217c4e0503187260e547b7502f8c3e26aa816c3351edd40ae299809904c940a608c811b1ee5409e29a809d04c9409650c86dca04714d428450218a12407e1c7838d1edd40761378a0104d5)) (q (ReplayFast.packedGroup 6 0x46262218440a31713840294fe78ad601427f9cff31fcd45ee7f98b4d22f6462c5b14ffd9fe63ff48c48b4ea197432c7d652c5a58a3eb2964d0cb25914be696292c8a5ef36ec6e552f59b72372a979cdbb1b914bc66dc8dc8a5df36646d452ed9b32369a975cd691f394ba66a18d58a5cf35046ac52e59a86355a971cd411aad4b8668d8d2ea5bf33cc68452dd99ea342a96dcfef19b93ef662a8fbca5b3315c7de52d7985630fa96acc29187d4b4e6158c40a5a3300c60a5197a32e2fca967d19717e13f9e5a68ffc9fe73fcc7f38b269fe72c8c59d500d9c3a40327f8ce1b20193fee70e8e20a007386c71052cda59a2f6a7d4d2cd17b1465e966919717b93ffe7ff8bc0a59b4b347d490031ff63fc47f98b8aa59b3ffc5e252cb9ffe2f0a806ce1f20194236708908c9f5b38047d652c99bfe3eb28eecdfd23b94b1e6fd91dca197375c86552c59baa432a8cacdd3232946366e891949fc3373c7f04f9d9aee3e727f1cd751fc542fe6b990bf231a35fa85fd0bf1b154b0e6a492c19a664afe68f92bd9a224aee67d91c999ca3f068c78cce9fdf32847f74ff7993e3fda7fccc9d1ff1464664c9000a31f40148c79191192e3f046535191a32232d28c7d18f19853ef66338fbca0173194805500998c640228c9cc5f200d401695c9005232631748e48c6ca327464c63d52b9988e4ade61892b598364ace60392b197f24abe5f18fed979e3fd67d28bba9ffb2d848bd4fa5a3163e947fe8ff517062d7c7f64fa59f4a2eba8c5cb4b23132c8c59b4fe595763f927d7cab91fc940368068faf231238aa7d7cfaf1c654036806918b231238a28c5cfaf1c61432e8658deb23163782865d0cb1be946568ca8de92316377a8cad0cb1be53f867f08de7231637727f0d0cb1be13e767ce918d1b053e7685f8d8e9fc73f8c8c68d809fc742fc6c64f959f2a46346be4f95a17e36227f7cfef1f2a3f046574f95a32232f27f7d18f19953fde7fb8fef1f8232b27f7d19119753fde8c78cc89ff33fe47fb8fc119553fde8c88cb89ff3463c6635001a0023fe47e08ca89ff3464465b5001a31e33127decfbd2002472463a5001a326320a805d00b200247246395001a3263202804d009200247246385001a32631fa803d007200247246375001a32631f27ffcfff20023fc45c38ff89fff3e945d9517ba2f63ffc7fb8fef170945ee7d28bb09fcb3f948bd8f951fc63e747f09194a55b19cc3619212a2573df41ae8f9322560c1a810c9b50a6240827b4cf7901323da2955cf7b031e05640a152a99efa1eb43c18760a54f3de42e785c8a54b3de403e8074a5473de405c809900e94a8638f89aea2b73de48ad512584ea052c892911ea2bb3ddc8ae50cd9ef6433294fcf79013a01d2881cf791ed144b689689b4a21f054c887510591a623548829102a53b3e24423889ca5373de403f837700e94a667bd818d02b6050a7c8cf9113414a5e7bc85c8a52b25d44d9897b20a542767c8909ca527159c47b5291866e0cf47e689b0a51f26d41c89022a51b26bc15e904ca51726d44ab8940a5130f2c51083cca2ef032c7bc809b06ee082c8bb52878d7a3f0a942ce8b1d320f22941c3cf13ce0f22940c9ab0c322914817527f935e435450382aea4fb10847c784c70a9e15c293dc1c113f2070a93cc9b50a2228ac2865277936a144c50b850ca4eb1c8c4d752739f0202da938c511136949be28489b4a4db144c4da526b890626ca934cf870eb1499e7be8760a4cb233c4d95263919226ca930cf8d131d497e7c28798a4bb231c4d9525b919a26ca92cc7e71361495e7c78570a4ab03dc4d552538c2e26aa928c6191355493e39289aea49b1c844d75043910e410a925cf9b13521a1a924cf7d060d491e7bf85c2a07b40f44d852458fe226c2921c7ef136149063f489b0a47f1fac4d8523d9ef6050a91dcf89089d48e67c18692a46f3de403a523581e226aa919c0fb135548c607989aaa45f03d44d5522d81f226aa915cf77006148a60ee89aca44f3e141985225890a26ca911c48d1365488624589b2a43f12244d9521d9f0605da90dcf8b09c948660ec89aca42f3dfc03452159f3626a434252139ef619aa908cf8705f1483e7c7899aa41b250c4da520b928e26d2904cf911341481e49f89b4a40b25244da5203928a26d2900c941136947fe28589b4a3fb0abc4d751fb856226ba825d04b135d47e67bc85c8a3ef1c8c4d751f58e3e26ba8cccf910aed3e9e2488495137d3fc67f88fa716ca2d9c5ae8b5b1f6a46647d38b6516b6193c5ae5199935604845a48b4d16722c848cc4fa79f4e47d48fb8fa71642466459d8b231fca45ec7ca8fe31f3a46547f08ab913ae2aea8fbcfa7166a2ce45909198a3eb2ccc59c8b21233147ce0ff82df0569439e6a290e71a8d47c64d7873721e547be1e5904907ae0f4c0fa81f7137d47b64348fd4a3d703440668f6ea3d326ac39885dd206d479e4288a6910ad47964d6815303ca41d28f1cf910aba15da835ce7d1ce241aa8f0ce7b1ee5477e47b8a6b11e546568ca8acc9f5b3eb470451dd9f5a381a7d3cfa716a53e567ca8af8a2f745ec58351db921e23da8ecc03f1cfa0d5a8ebc09f05d209928eac0d50416473a8e9c8fd11fe42028e8cde3123237928e7cf7906fe45da8e6cc2d0df630ba76cc3551db20d5a8e5cf851ee54726635919f18d1) (q (ReplayFast.packedGroup 6 0x109c21789bea927064c0ca88f4a92310cc20a548f885a107c4295405935e02f4a02548d814217b41e4548b92ee252aa44c4df09b223e2a43c31707aa4a0aa42cb5d02422d6aa41c889136152063b288aca8ff00d4915547d8c7e3c6c31d547b936a25e490153f7935619242d193f714864942a3cc64b0c9a27029fbd3f7135551de4d889b3122e25dc3be92651e9e4912a3acf750b5e44caa39c6470bc618faa38c033009248aaa37c4d9098151b62f392969f2325cc7c8546b8f0e2342a34c9af03260b8c8515467936226b40af9243248a16cc26f8fbaa8cb00e491554638ca619444e05461a4d6488418b8eb91ee5504668b8d2b1a7a5042a2fc5330a29506e047941aa82b26bc16e9414a8bb25c47c8545b876e0ed487c545986de0d4aa2bcbdf03f22f82a2acc2d0dfa30ba8bdcd251f6b34e46a74ff39fe63ed48bd5453810a4ce2a28c12d2421513e66a8ceaa89b36f44718dbe9ce749547399230a8972f7c0f68be0a89335141f38d46a81b50344d854479b3e36c2a22cc051819510e6168701185d51060968f729f23246c7c8543f920a23d2a1ec035286550ee3b789011e7150e618c926aa86f137c4d65435842a085c7b754338412082c7b75431936248fc530901aa85f012c90c542d92ea15044d9542b82be26caa14c9b1215a16bc81e5411a5d241149758d6525da3f8ca0854278baa3dc2a12c03b1ee5508e5ae8b5b284304ac0988f72a83f484c7b8541d9a7a354aa0dc077246d506664983111929505e4d782e3282b064c8325413a34623d2a08d2f11b2e501c6d1940f9b6a3712a06c787122e4912a05c3f11ee550266f184df1bc9501e97c918d211a4b1c80190b11fe150164d782c121f9500e3c0876524cd500637c8f74a7ff303461053fd8ba247e279cc8ad1e7222d29fdc9af20ca28148fe53f98c86292431e53f78b46192489353f592024f8a9f9c6470bca18fa9f8c9b5041a4fbe28f91fea7db17a48fc53eb935e0ae416b904aa7d314f40af91d6a7cf201c40189c0a7cb26ac32385d9206d4f8e9ba9384a72b40f49ca53e18a6a49ba9efc7c30f7e22d29eec0c3018e3dba9edc72f274e1c9a9ecc86310de42ba9ebc91111fa23e29eac76925514f4e265804106a94f4613489fd04d54f3e06180c726794f369ad91b0a79719d447188aaa79308649bd53c783ca45ba9e2cf6113814f0e76c933903814f064da853521294efe8fa8a51249d4ef62cf8fa2a7774cbc8978f6f1d4209529dcc2cf0576493a9dbc27502a64d9a9dac1851edd4ece050809f0c754ec63b1877724cd4ebe21c80bf08294eb63a2874d215d4eae794863d1e424dd2868d0d113654ea616e82b4a74f1a6434a8f70a74b16847d153a3806a441a9d0cf6f225e4e5a9cfd19f273b028431d539b82924e660ad923ca69726ac061934aa65f0e24061932ea72f05240bc923ca72b26cc0af853d248648fc18d84df24d54e4e13b9391812e09a29c7cf8320914e364d587310c8e17644369036a66b47ac99a538b8d2a43329c4c9ab0bb6191c81b53879eea40e43be9244a70b22d4459876b0cea3dd27a6c8b31e9a22b29c1c86110d642ba9c0c76524cd4dfe397937d8d361c9a9bdc0c926614de629a8543240d4dde0f781f520914dd646b88d91ee94a9e2ef92a6a6e711449b8c95724014dbe4d6935b20a94d8e27a9362a6db467c16e924ea6d707a401f927aa6d3278c1d7536784da27ac13750e5935a439482353658a3e4d8e89a9200a6c31a6c48188faa6bf0cdc0639322a6bb1d9c954510793560b2c883535b85b20bac4df5359861a49229abc035018e05f49155355863249229a9c7350e6226ac0619012a6a3147c04083a8a12b42544da534f843249329a6c21f043a3dba9a5c9ab059601f49185349a33e0b748fa53478e8a1ca4927534583ca07a4824534382f606048fa534185820b54927533f82b248f299ec45908ae3dba99dc1bd140606fa99cc1e503d23dca99bc0d3266b10e420a53338f9a1f44456533185ba0b040bd82b4a1f343e44d9532f813a01f4881532d859e0aec875532b807e07a40e151bb8d3646ea994c2cb029206fa993c9b512aa4802992c1451ee54c8e01b819724554c8619f83411edd4c7e3c09266a63b1ee4428531b82920952822d0c71aa53e3e4358f8f0e7e4112919c9ab2466277c91753199b3a36ca98bcd9d1b5d3e566c98d711f294c566a58d5ca5774aec69d53139a4234ea988cd211a694c3e67e8d12a61b463c673530b99a2339a8c8ccd119d9464e8c99190a56330cc62452b99866313a802d2af183940066048c1ca00f30246114fed9fda2fea7d2cfa517ad47265de8bd6a57b3e945e852c3977a2f42960d2c12586357a960d2bf2582353295fd2bb257e34da95dd2bb257a348a95dcfc1257634527e0cfc1239233fa7e0d18f1f8233a28c7d18f200e40048028c9aa31f463c6695007a56e401c95c8c60a56f4ad495b8c4aa56b4acc95a8c34a5674abc9598c1ea55f4abc9588c0aa55f3fb49578bfc9fdb3fd47f68be69feb3e947fa8bd29f6f3de4726900f1f6d3e967fe8fa5177d4c267bc80c100fe085c03a5307a15a10fa8b7c36f0ffe20241b2916ea60b209c2e88f790d8a17a42e450639ef2178483150cf9ef61b448675303924a19ea980c92512454bfe4c3878ca5fb264c34552fb932616da7d6c2ef01c5) (ReplayFast.packedGroup 6 0x1a844795611911221a442e560f838e27640e2560dabd63dc43db88509f9f245c7e755e98ba21adcaf4560b8306061c7b75255a4aa26aab04c677120622b2b03cedf1ee5581612a8e9304b5580e6108c36ac0326cc26c921f144256c2affc0d5264152164d58b35290957f66e2918ca30346044d655fb83d20722afcc7b724cd442e13a910aabef26ac02082cb246957d61be95f38a3e1452af8d26b1dae4882af7c9ab083e26ac06393a2abdb26d4299820524f157ae40e88211ee157a641085eb23f1579e01b8354abcb47ec4f79064abc726cc9ba925aabc3207c44291e6abbf148c1d6512d92ea44b2aeec2df04f214ac04f826aa97b2054a5e55db88a64d52aecc30d06bd575e7b791172455510e2ce8fa2a8ab5154a218f74abab12644df55d3902a57464348852aa5b10b4436952ca23314f488c55cf82920722ae6cc45054e310aa7dcc2d29f630baae5c2c1038157261ac8a1f06ad39de73b8e7b2469571e04d9236ab8b02e405d8f6ea3b33b648ec8f72ab8710b442b55c1aa3a368aadfc1852b3956f63998909241d56ee1878f72ab732554ad255b7943e0eb2adad5a9293556ce4d984d924d556c64d984d9244156be24d88db13654e660c79398ab5b10b443283acab571b2c4bc894aab533efc941556d89fe140c0a4956cab4f0ec44ef83aaab4b10ac04483acab4726bc9d390e8ab333bfc77d9599135d56862168852ab3f027c1e5559d89965642acdd4971efe3dcaaccc72f274e4932acbc6bf12b6252aacac8af149622d2ac9c6cb12ee252aac8c041037d563e0258f72ab1b1e14933558b92ae252aac4c9ab025a0b1c91a558784da27941345585935a48a44ed91b0ab0705241658254ab0321b4429557f88564f4aabec3110ece0ea2abcc7a327014c76428931d2af155ee0fd81fd1f6155e63db9086aaef241447d557588560ea273ace751cd648a2a40d4811ee155ce3d19266aae3053c4d6556f85d23eeaab6d2ab135955ae4ba894aaad3493c8cf9074aacf05340e155658e5e1cd40e05563a16a467c8235561875a0ec4040830d1edd557e04383acaabb25d483b894aaab733844d88d011a064714666930aaab314cc2a1920aa637255c89a80892635555e4bb9206aaab48c4748922ea6d30dcc186936922e944c63239130aaa706fc75881c0aaa326d44bb9172aa9f18f45238640aa9b1e74aa5c86d10a9552612a8eb304b1551e187835caa8b047408f89beaa87051c0a8923caa830dcc18c9358aa7f3b8c7b9553d8f62549294dc09d253554ee2d989b0aa733a5c7488252aa6f00e4a9ac187037d54ce4da8977127d52167f98ffd290a2d22a98c6992a5f16c49d2552d86a6288c1ad552b874e28941d4552986ea549e28f83a8aa4b22244285411935a05540f29228a9433e0c7ba51d1a3a252846c88d071a323404a084fffa8122f344d68bb928963ffc5ea8be8a80f4744a0352c5a3a24b12975d4a125d53e566c894a11f293f868e88fe0a17f528485f52cba8124b2a8c9d4192325463ea0494191f5e463c6764ff9a8323fe295ad4091f5e4ad46274ff7a8323fda96dd41925b53ea6a048fa8aa4750247ff4fa59f5e50247d252cda8124b32986cfaf281250649865005a8123ebc80252b3a8123ebc95952bf9f5e5064a0492be9f833ebca0494191f82344a95ecfaf28124af295bd4091f5e4adaa90cfaf28124ad46244feda8123ebc7f64ff5a8123ebc7fa4ffda8123ebc7fe4ff3a8123ebc7f952afa8123ebc9578c22a5a34b3c96852bba81250647d792baa5f3474497c50cba3a2432a964d1d1259146568e89194a31b47448c652ef9b224bba976cd9125d93f8ea508fe29f3b52846b58f9caa3f36446ca551d9b22365aa8dc879241d54660ae923caa2f26bc16f928caa2b20ac42855139ede3f24a88c3190789543e0df8e75038954360c681911edd542e4d580c92a1326ac2118e72aa0f26cca82c15f04d9540e4d791fb13e64162a80c6bf135e0b74a5889f323f553fe86e8c3aa9fb23f447f89c0a9f71c3c3858f74a9f322244d854f793663dd49ba877d214d53d63d889b0a9e70b040c481be9f7f0c6c7df5255a45a274c92a54f19032206c7b854ef89b2056c7dd54ed92ee48364aa920ca9d73b6c7b954e9a432282483a54e799ee45bc67c54e59356108c01b9230a9c730b41478c2ea9c30f7c1f289bea9bf0ccc19c8f6ea9bb26d43658979240d536e4d782bd24fd424e4da8535212553661db83b904c9535e5ae864f16b545ee68e90c722f5535629e815f04cd534e9ba90d0a9a3053433b825ca99f26bc36589af21d61d24528871ea99b4dd445954cb8ace215aa64c9af0326531e16e91faa98b37146e391011b5a36c2a61cdbd292e36fa8fec9af05be02f48fe54c19f5e50245e68feca97f220c42e54bd90ca214aa5dc9ab245e277491654b9810609dc12e54b7935601042159106a96b26b416e94b382be46c2a58c6bf043652be16e9058a95b423496390b1293d52ae2b291f4a9533fa447954a78f361e847b854a581920af42b2927ea947236c24e89b29fcb240447c51978e6e02244d552cfa8124b3c8cb944b1795465e7d49196a8132dfc0a68b80a3a347444d9940913593ebe7d780451fc952866b7842d1ad9527e711900ca93b179c8fc549b92764972a4cc18728fd3c96792863aa92f238c4708f74a92b)))) (q (q (ReplayFast.packedGroup 6 0x14c429f920aaebf106c1b88414aebb0aec9d4575b86e20de47ea5051936a20548285759936a207c90354f3808253cababc7310e4d5d56109838f01364a92a22cc3b238e4734a225753a26a255c12a54a3ab5e528c7b95751935e53244f79414ae9f33dc4048cf8ae9b437461b559ba946566aba5c51d24ad5d26432879d10b55d1e4aa956aae8b0b3c92957438e561ce44e05741885a21949e9573f8b3a3dc2acdd5af2b355cf604180fcae770b7c1358ead04c95ce67579222ae6f421cab5573585be0992b99c2bb2c095cc64d9815f2b655cbe13c8273137d5cb6b8989172de95cae7288e4b203d5ca63dc96b8ab0f09d40ab9586ae4f1b0c3628f70ae4b1a0c90954bd8f4e52f2b91cfe9135e26b415d927ea9171ae4a455721ae26128c47b4fcb8f623f2ab8fc379240d5c764d682dd03264152b8dd36704ea4512b64c9ab2d9228f49c45719813e10e41e256bfad7e26d2b8bcc5b059e3162966d2cd179a2f52b8acd0f06f23432b89d4372e2326c448b89b2ae1f44d44aa83acae1b195432d8f74ae1744d4275920aae13080422a9518ae0f02241658255141e094ab82ce6f1cd6071ab81c41f2b415c068cf81ff05695bfe2d88f70adfb3b4476a83aeadf73b8c76e83aeab5b219421695ad1db60ea2808c9ab1ede4f7480856f9862a4922b7bc94d24095bd64d9853320a55bce4d5842b0082470ab78c8af14ba22cab77c1eb03ce26fab76c5d323f15bae7b9910b010e5ba674896352c8a49cab73c8f914a623cab72c56703260ad2b71ce6d1cf24862b70cd291b8a34f46da8d532ce65702b6fcbb923922fa45f5944b17964b0a833c9af01920b04864c9af2192419aae8cf9f2ba15b764bf9208adb725dc35c895712955b6682f8850a75307fc9d456d78e9218fa9bec74926f95b567f487490e4d5b4e0228fa2ada3022412a515d9dfe4572b67c5b113615b3621089bead9753c4b0f56c99356176c3239126ad8f114c22a966aad8b37048ca56c384b6278c12e56c19d4259aab5fc8152d595af64d780d328d15aee0f881f720915ae640f888510a145768d1915cad6f0ebc4f183b0ad6b149492b56b3a15a22148249288ad631edc3dc907ead5f26bc86a89f123f55ab64aa8faea5a71d248fa54139206504a96bd2d725a630b46178c2514363062b55c95711595aa61bc837123cd5a9e432881510b93fbe3dc88f49e5b49447969252a583083415a4f63915a3d8c4585409911226c27d7c9b52402296c90254af935e064ca5752ef819249327e2d3e326ea44d4526896311623f143b88f75271e0ec29e2c9b50d8619cc4ab903b115a22bc7ae93c4a7573ec44df852307554f1e33b814d0cea4f1c0e153ada75a4eaa7fcc9ad07ae0f4c9a293ccaa3b42bc4e0895d115d4bae975951c9f3b3e74a8e52ed9f3a4bb2804d0091ff13ea67d48beca59b4b345f7551daa3a4bbaa0cd51d1b4942fe85f8d4b1ac53e567ca94191f5e50249604ff79fee50647f78cdead4b3fdc66d551f9fee336285fd0bf2a3d3f8e6b38fe2acd70354b355461a8c226ca9c3d3871361599e7849666ac431decb1056a39e0a3d041889266ad4326d41079556a9a7534c4d9569f8ace0af406481932751541e35f869b0e5e1c9a85cc7832172293c932501d8a7a025c80e8e9b0791565e40a95969f9f3f3c4d955a5a26a5692adcd1352b7150b64bc8975285a541aa77c18f29dd483690689b4a8071e94a01569d8e8a192c31e53c98aca4f229f0c6bf136a1b049f05347a68e26bab4dc825263d5a6635e85d523f14e6e0bc939aad2f26d44aa8940a2070ddc04e808122054c8e19d9322a38326cc29991c09f6f391c7db547f809a51fab4ac33508a65502b49c82127d952863ff914f10125282b48c8292af157566de8dbf22ae5752af2d5e5135d4e6622a9398a9d353a44d65499818a5262a2ec88d28b94efe9df89aead1f26cc7698ee109095a3635d866f0d2a484ab45c6bd0bbe17348fc535d90264d727d5c20f1f561c748325689862226943b951c9a5964722b43d19f0e92412ab42c86910ad5a0e3dc87b71ee15a064ba9204a40725e4901567f88a611547b7567d8d7e4802a76d07f29d959ee88a9248acf325544da56778ede258c41b5675a05a4922b39cd651fc559c62a09204acdf134492b522d935600dc916566d92aa4812b35c0d71edd59a606480fcaccf4dd433a88aeaccb19cc909566385ba056413756619366235c3bf9262acbf20343c2961eacbb26d42b2913eacb7245c7e856598432517ab2bc2bd04b159562b28850aca7166c7d1565181aa48dab27c0cb019e3dbab26d2eb25d9592e6668cd4a8ff02ec0be947eac475874b1189beac930524807564790d2215ab22ce891d1a0962b21c7b90f6e5312b20c91726c158fe6a7963daa3e358485f563b8e6e589ab1cce5b1ca6442c04993d0ac6f23746df56359d2a3a6c12c4e919d223a5c12c5633935640dc51e9126ac631a6c39b94c50e4d58be3a48726a98b1b243638f70a93f366c6cf8db725ee4be4846949f21624b1ca62918cac5b1ec44448850ac57257c9075629935e0b3cb13d1f714b24932b12c7b110a1588e67b836d19f158863b19266ac3f1d9c933561d99f20da467b561b869633da98ad3151f2958663db8fe8a1e31ea48785271936a47fc5149270ac2f26bc3a1872d249d5856444863aac27) (q (ReplayFast.packedGroup 6 0x4b3c6018c16a5775c54c028b212e2e4aea846d0ef211942c687790b0b0c35c5468b585fb00a3002c2ed80517fd616eb8a8d18b0b3024403c9650b0af011435781beb0ab0b140f381c4b0a71b443698f4130a33fa447d583f8f6260fac27c6250c56496286bd0d70c7d61364d8888f0b624962c25c9ad03ca072281fc78724c9454e8a9903f20e16126023922ab08f44c431054018dee5002c22c86910a5610e2168354b08300e4bb8583f90d252fac1ec88f27e651d2c1dc42327a53f06c029715164233847e054ada1de4b24a5658398296583cc1bceb704b560d6a518f81292d60ce89a80892a554e7e0ab827522864e7c1345831829a22baba9c0892ea560be1ba971eb057240c34d88f4a02f134c0e0559189a6240cac85819936a20549935825819203140608293054626c44449825267a60644da953d0f6246ec415882910aa3fa42188e9f22c6134c02081bf1d42445c7669016b04b03244d88889304a0a741538293054660aca9e87b106f22054415882910aa3fa44d68431286e60bc269890112060104ae59553268a07a4a29853d26d2445c7bd815b1ee216c47d18613246a02141d1946106a6453c81e582f81920a9c14c829d136260aca9e882b105226b47f488890f622154c12829311ea60bc88b89b1054e0a74064982b2a7a20a44158fe90f625a5447a582f88623deca778f712a763e8c0218613011248d2b98c53d2e6160b633996aab05726d4298926f06f258b2a1bd43709b223cac14c8892f1f1ec442a56b3b00a2c8495e944b21bd4ae695c9008b04b0324c1283792c5a26c2c0ac4d311e9609e4da89572cf960960649825304e60944da82a3053226b4c0a80e901ca02f414e83af061a445c7bd815b2d6650dc26c89b111121ec4bc786a311e55acea838fbb2a764604bc58e8b025646f4b59954eb04f26d440a962d1361609606280c1053a0a9c99e83750a62147c28a5823aa763eeac10c379102a0eba74fc90111e953467599366b02f0c641e4581585466054c0b94d10532541c74f9048b03f3b8cc0ecebb1ee54dfe3a486b326fd3a7e75b8ead2361541e7368e7921a56056c0a91bb13613a6674c8e7b2c0d5346c0a94d112061a6c8b189b0a9a353443d889b0a9a36054072853d29a222244d854d1817a032434d98173032240c14e829329a20a64153885110aa0de493788fb135a53d43a486cb2a0e1c9c12e9657226a147c90588b312e625a47ac8f570c7a54ec74f9695222d605e26c89aca9eb057c9b3581b9d6e0972c0ace9905320a4c1519815303653d47368e7921a553d6a7a9048b02b0a8c1498299053a039c74c83d5302a3dccaa9981109a6132c88b95410f76605c47c581b81d2039c2698901037e554c0e091d91d423b3488b581988aa114c88b54f5935a4604a7a9488b02f50dc8c058159cda39e486958139d723ad40e3581182a2051491e51c7984e471ab5dd19f0532493a9bbd3772d763ec2c07d037147e40bac06c0a1012a190ac05c28f05163dcac04c5652499601e0c089acb00b2fd41038bf6a9ff306461294feb00700fc1ab58018c7a18047d157ffab8236d2bfec7ad0f663dc2bfdc04506a94c0e98186d6abcf10acaf357f991ae22d29dac18b27695fde89297ecafeb4ac48c957f380665722984c09d06ee4c22bf8ceaf1d764d9abf7d31126295fb68858f73010e0972bf5c3cd13d60f3abf4d04906ea0eca9c8c53527215f564d785672fa95f9e6168283185d5f9635f89af019205ec16094b0afc7301486e8c0d2c055f864d782df01a64feabefc2df03120b0405e856305695f7616594b8afb726bc2b39750afb33dc4af59266afaf14d48eb57d5935e034ca0a57d396422d24a6b8ff4a90b442c1374ffd96423ff4a42574d981e3084ba650c38a6a430abe8cf9f10a55cd604f9734af9f547c6775573903a55cabe6c7a50f563dc2be5c08b04a95f2629a83750a3e415c5199094af8f3dbc04e83c4af8b240445a57c38d761af47b84ffda9ae3ff2be0c14d2b395efe2f68840af7b064c9d457bba10e5dca94cd33d25315ee63509212af6f429c532925aaf6b05344564fb3935e0aec4d7820d1f655ece092836724755ec689390372c66011416781bead9b105cb665535806a54d2bb3c9ab02365d9abd7c3d9012a4a22bd6ccf7229e33e2bd5d009186e3132bd4ccf7294233e2bd3c3731edd5e9675b8f72af470dd4bca57a1935e08342b296aeaf3f3a8c132579dac7a367abcdc3c5144a0f1a826c9af05764132bccce971ee555ee01f957b24f55e5e8bd963caf2b4124a4383cb012a3dcab70c1ff2a05402e1d48e9507614026b8b90089f2b5c5c7ca4fbdae2e4b5c6138fbd18764b6c62892df20164304a8f92e319de593468292f11a325b84a035193ae2e464abc9d71720154b66b8b92d8af235c5c7de530dae2e4c327e0d7171f815e3e06496d8af1b2534a3c578b9ee6412418783aeaf1321b442e578786ca48fabc2c21522315e0e29e9781812e0f22bbfc3732efb0c4c924577b885a1ec48395779922e23e2bbbc3cb079242b47df92449d533aac75481c4aeeb1bac378863eaee726bc16e9064aee30344026922aaedf26bca3c873d23ed514e1d883ad061e514abb6c5170a365bbabb5c51b24ad5da64d785632ea15d9e4d5803b24653a167418e8504c95d960af848eaec70f3c74783c4aec3) (ReplayFast.packedGroup 6 0x2172bf0c9af0aca5f82c38c86930e166ce2699720b36325aca7e57e184325f827dacfb51fc566be0e289d3038566b6050863e9fff3ffcc2e56dfadbe6172c30cd0330c166ae9e59038b3531d24cb059a7b31e30dacd2c9ad179a512c7e05955b2aa0f3acd1d4df28c9668618b9282b33f489c99c599da94263c2a46d283079e5234856863aa1631e9c7f2594196ba2d6cca09422a3bb432c7f0908d23ba3fec858900cb33710cc4df5999ac165abaccbcf012ba166563a2924eb3270b8c15a58098e626022cc8c5e72d31663e8e68c18b2f765ec8c9598d92c6662e0e3814d115963563be98d4b31326cc46b877d24c9661e7df97eaab3f10e4acf59859e223c2c78794f6a39730b461794fb050a0a0c8e559838f6223cacc0c7490e3d639e0f398e6b2ff50646da597d808a494acbdd9192561639635a98e49f7b33dc67c974f1f7965e62d7954e9e2b3c549294f1f9e3e494acbbcfbf2f3565d64d68bcd28964acacb9cbb9327726b45e6944b327546764d791172339556eaad9860b2e333acca2596f8e9203248fa596da1ba30dacb5d7131fca1e7c4d8596986e23ec494450a9936a14c4854587d86e23ec41e74f4f9e9e61f2ca4c9af041a116422b9948b2af655c3d397131fc9659e01d81c6b2cb0b74826596385b2469acafcc512f2565766de94a31b7d655ecab971332ba23ccc03995f32c6619c4d859639356010421198d326524d2ca6f59618d661cc4927595faa7a26c2caec7b113615d2e2a584212e95656e7f494c50e9247d2cacd33d2bd9634e02098d2a73f561c9cf595789a65c4c4d887b111f154462988f6f203e5442caad7632c0f39f4b03595397d26172ca8c4d311ed653ea6f9354af8f3f24be356adad5a26d2ca6c5190a29652e0a49518a18b147c8625949acd64352ca3c09704e164de2ea9936b28b3404c3059438082572aca0cf832e1964fe7e39374ab43634cad08354b27b0d84b97593ba586437ac9cc21104263dbac9bc6b72939545e4d780bd2a2d63b63cf98ecb26b283c1335933840264c60ac91d6b25f1b2c8fa592d8d02236433a86f7247164ae67b91d0b253095c4fc8258b24f59acc92c1493209648e86f8c0eb2434ce493d591fa7a2647689d910ab2372d24a6b92aeb233437c80058758bc661d2c8bcfe1322b4774858591399ae33aac88d63d19aa353c675990f9a72643668098611a49642e855894ab2131dbcbe25907807249eac82c2bb02f6583ac81c4d1137d640669c963eb1ff313480458fd80f248daa9fc3cf2ec654fac7dc09f2e7563e659989ab1692535c80258f7936a5c9c82858f58a4e146489f574b859a5d2ac79c3fb06a963c61ae89d906b5496e47f89b329fa42bc4b6925aa56f4adc8c958ef840a5f5aa03d2ed1fc64bc4ae0940fa81e501ac3fc9b530fe6062c52c2bb041a6292c76c9171fc95e864d782bb2f4163ae6de98351b7d576e1c695dab1d3349c69c90c71a9d636e44498dab1cf0b240e058e58d065992c71c04d01764c8ac70cf7131bf16c47d15441824e51028a9c69b2aed45468a89152a917256ca4558dd91061ec442d51f3817a0af48f958db90ca1e9c42e58d98bd25a62987d30b261d635e064962cb1ab1ffc8c758d388460d52b3ec9b512b659f2c68c7a711f5633eb5896b8b09b3d04c2658cd985a0a1461758cba0fe51b2c64c88f0bda18fac63d3b7228963167c29130b187024c7b958c1ad06574ac5fccf727ce33e2c5ec38708464ebaabbc79f2aed4df6365937cb15b6214c5658bba4563dbac5cc77d0ffe4902c5bc9af01a6505a811c387204562d616b82b723f562ce8989280b1531b24c5458b1935e1a6c92658af840e08649265629857658a2c46ca4f311962b6c46988a9e3f3c7c81b58aba276443298fcf41263d62a62f596ecb14f3fa4c4958a585c646cac51d0ad0872622a98fc767263d62863b3931eb13f4654a56589d91262204857589b81ae50cac4cc9af03fe5322c4bd4491ee662566a283e31a8d624e480879f11f55d1e4079746b1232244904588faa7641d2c1fc80b307d62367858f0f30dd622ea399474b1133c2ca3a5887a1ee2172b62cdc51b625b14a5658859e123c34c3758838ba651b2a66cf091e1a19d4a6657f98eda5fe2c40c7670f06499ac3fc6d10da63d0484387832d9561f67a5918eae130524b84587b8ece5a6ac3cc5430a664812c3bc2cf0e6e60e2a14c809285161d67878f0d2262190c5209472b01730b4c058c2eb0e729243215871ad06221442e56538b5a3fa4b298f70b0df26cc9ba926521a21df43408f74b0db5b34bfd586b829248f2854c387215161a634090d0a7df26d41be93eeb0cf1ec4b085843b01e610c81b58658b62553ac24c0333091618e986930ea31f26c480d8a4124894ef62d893bc9f7b1ffc7ba52c7a58e42c27cac80b110a5a12c02c2cf05764932b8ad715164260147ca50efae2a43bc7de549fa1de527a8e8d71521de4742a60d80516425302a03d0ef280d4c3eb8a930eae2f60145909717231d4ad6590980525694b86b8a92e0a1835c548604fa596423e92986cb21300a4c32802cb21300a4012959cb21300a4aca95fd715300a2c84b8b92bea57b2c8495e52b79642601495b552196426014a904fed964260147f64ff596423fd27f9cb211fe5437ec0290dea55f601459092aea5a3601496852cfb00a))) (q (ReplayFast.packedGroup 6 0x6b3e1748b48b59b25f4c485acb811e4f42d64d33903c56b1e4059aa29d7b3af491458b393561cdcc595ac5936a1afc8285ac3ad064d82d60c9b50d7e256c90056e9a2165ba47b95abf922e614ad5ec73724996aee39b8726a40726d43659202ab6326cc0af95b0b573064c2b384c0b56f07cc7b95aab9dba6aaad5ad19f05ba49d2d59c90311596ac60949aaf825e3dcad56c499092626fad55ced124496aa605091cf1edd643eb1e990f1a9d44b64da880f225959b6b3689b49d6b3ad412952758e6e49d2d53d3dd08461052d52c2e920a96a8e44291e6b507065cd414eaf9d5e3ae4ac25aa19f363eead4fc28d05123dcad4ec15304e16a6e1749a86b53308449cd5a97a896654ab1bd6371b796a560509a9384264a92d48d53b2a9d6a3eb41885cadd3020cb745a8d8f625902d45cedb22156a26102853520ad64fe46988d5327d6a1e299815f04c954162999504b50b1cbcbe1924cac07580cc7f4f998e923e62d41c18f1edd6a0688593d0b4ff1afc397924cb4fb1e7cc28c90130a169ee398924cb4f330dcbc95a7782963dcad3ac6832e4a22844685a7389a623e2ca7d94f1edd69c67fe99a9166969be9328a4f214d69b633e866d283d69ae38a88f2b4d324043cf88f8b4cf193c07e5a659026205cd31cfe9330548be0208423245d69863a4988aadcb50ccb725a5f936a1b2c4bb920ab4bb3414c2d5a5b8f3e3f92d2cd7f5239a67f2d2bd1c519993eae06982e31f553c565388f151f3d4fee4d7822301964fead2ac45f1b7962f619b98bca01b26bc2b282bb329163f6c7e8f6ea11b42348065a538e621c9ad28c4192921693e10386bf24dd51f6447947cb49b179c31d52b5840a57d2cc7d2b9331e4ad2d25cfbf0f0e5c629c3c9b120724e1cd24c5af2079691e6a78fe2b437083405e9a1ab48b0dd49f85079935e59ac83c56e1935e0b74b705a43b1d23f8ad20c9af0312419ad1fd6a519dd68f601d927ab47735447f152a3843e4a8ad1cc2d32ed5571e22e9115203e571ad1bc18530d555e6abc8f70b42725d429b9a12b46b2554ac95709830a5c22847c51f06ea423ad19c4cd2f6968c633996f09f6726bc0c48fb313e266e2d17c20d212164c629a821d326168b6aa98f72b0770cdcc1d5a2b8d66500436e5a298cda484ad13cf77222962164d98977311a1d24c42988a9fe326cc4ba903ea007400c7f8588d93666234cc25a25acd6676ac55c2e9013e10e4c555993841a0aecb279992a1230dd48485a2396ba5c345ad5a21a7de28c4d095a1f88fa11c493751ff946247facfbc333067267dad0ec19f21a5686e160817b332568667f992c2b42f3414c2f5a09870e6822d0ad0312069684e1be9090a98f26bc0bd94c6b42301042119230b41f466c8d95a0d8a3e022412c54079a7e4c4ca035a0b8d665d5ad04c53124dd3f86ca298612e9e4c2ca7d97f4b22b05eccdc58a582f66292865cda11b62371c8c690cb211a4034c8a8fe11b86681e6cd9316b09361247b7574991065d22cb6cc05181a401ccb65a058596093cace5a039a7e354ad00cfbf21f167fe4c09890a3bb37048ee59fd980a4acc86e97f4b3f761047b7902b843e40aaaf6c51f2bd967e64428856b27b5cbc1b3993ca63f1a8498f8fe8a0570ba481559f7a67a4e82cfacdbd2b3636fa970c97912953fdea0c949eaca73becb2954538856514ac65cf031df6632a94cc2211c9a4a62b65ceff1e0a5b2a9bec73726f9665e77d9996a77b1e849de52d9a5b23fdabc8d7911fed4b6e96c92da9ff75e4496d508da11a3fea801d08d2005616ec2d92e0b3e7616c695585fb0b634a27d4cfa930bd4b36966985eaf27314cbc9585d97d661727c6cf8d11fa2702b9bc81f2e6d5eee10397baa69f081c9a75961b2c226bac6ad8d51361652e100994ab30366044d758f5b1ea26d2862d0c5136967c6cb089aeb3df2054c335153922e454ac50c80d31415f7e10c97deae635cc44d9585789a6615abe4d7c91369430e86189b4a2bb3bec8ae56679e1a599acf6c88913615a8e78196a2aa03081ca80569f83fe5a7a85cd0b9136567ae10386d4b35366a44d75937902e64daba5c4d12e95603ec0789aaaf6f5edc4d9575581725d52bbfc30b2efd5c862699720a0c341844d959e9aa76467c081863caa631e84a9854efa9de26b29c5c6c70d064e2a7ebd53b1fad3f7e7df8fde9fb754ec7ed4fdd829a3f72c0fce9b303d464e01d811b03d2012c90b52b1a562464aa03cd531a9e501acf3c51f2e0d67960648749249d678e4d988d90cfe5edacf0c2cf05824932cefc8091ee9610619c98409ed302047b459dd82f24ca2a2cc03f28b163f604698fcac5721dcb1559db82f65d72cecc17d02f23dbaa90d5212325597eb2f8fe8b08305f4c2059d7810e49caceac73d0e5a42bace9c7b111e56746102823704d9673e1328e8d04d967360a6960eb3971b4cb4159c9986e4ae2cd3d9a72e9964f6c9e910ab38f442cc945009829a095295ad2b520113cbe797902eb38b24043b788acb387221442b56e1935e0aecb7059c191065032c26c9b10f0e6132c79c41131e551f62f689b3130651cc31f947d26ea5edc93286810efe44c2cdfd1250a3e5baacdec535318d66ee78b8f70ac4b220cb1259b9935e0aec10691fab0e744c4c399132a81f4bc4a0759b7a1be401a958d00521ba4ac2cdac7a7110a) (q (ReplayFast.packedGroup 6 0x565c27885032f6a559c4d590b7136168f6d1e8f72aacf0b2cb685b89935a4ce47b981552b096dbe0af82e904e1576e7388f72ab2f565c4d895db0ac6140427885030ac254f440a89ad09b205fc4d786bf061e6dbc92790eb233e53d4d43815f1d1a4ce48d85b6f8e626dbc4d555979362576c2b1850109e21584acb85610ac626bc4d886bf370a69eaacbc9ab111226bc35f9347135a26cc18889572b2e6e2402084cb111205fcab3934528a61ec47cb5597ad5622bc7ae88d52b2e23b4db7924cb71754ec92c51ab8e9a410aacbc8152b2e25bc8d55b89935e69fc3559b878cee5aaadc2d53d37071a84351905eb7033aa48245b7f9ee2417c9545b7da6d669dcc2a5b7ba6d63dcadbcc81523d96dde7499b50b6eb26ac0f2933920526dce0429254b6e30f6474a83acb6df05fc26580412aca6db69a29452b6d71334d8f524983ca4922db4d05f2db549260a991b0b6c73fa4d3d55dbabb626c2ba0c95712953c8e7df87812f35576e2b095db102a47b44d58f232e823f52ac9d3392ac93c8e2b095db102a1eeca9255db8976158c2b095db1e4626aacbec3a906aa022ccbe4f23935e1afcd3d953d135e20a44158fe8abb7140427885612afe1e744448855085a02241d45b5f861a6d7c4d983352bb56d7e19a8a330ac2158c4d784f10a026d7c791830d0aaa152428184f91362564cad389ad26ee05fcdb1893b24920c647df86bf36d228cc2b08563135e13c42809b5f1e460c3428184f913623df4db1882b1fd16da68fa919f096246c47cd891724b96d9e0a6867703896d9643d8854ab2726c4db189af0d7e26ac7be882b1fd269eadb1c9af24921afcdb1900b07620ef4ac99b6301120ea2ac9c9ab0e623f544d6924f10da467c265912b12ae564c0a98264b6c710b47ea521b92ae55aa773ce6d246955ae40f956aaceb26bc3948743249d3b563a590429e470c344d8856136be14045198f231daa5df43dd90729e47158c4d785611e4602244d5808701163df428084f90a0628ccb3a8ec91dce10b443684cb225626b40bf981f243620ac8fc93ab233e443cb0b86ef063226cc374874b27b2434290dc17f1356132c4d795a322423fa4c024ee793563df47ea882b127a568c77356758a0228cc19a92489dab3944727842d2d6e3b54b3a53aba77e4ee4890581f927a1b4c36897fd2a493b9e4d69745a67205fc265936b24f63dcc022974522453c8edaf850109e2140c2b18561146664a4791850309e264a4daf85010ac615842a4855514663b9a791c30d07526d141d589b1085a39447be8e4f099640b4215924913563b547ea882b127a568c4d6817f26724dac93d8f73008a5d14aa45b6193560b2c01d91c29dcf39447be8e4f099640b418695b736a249241d48ed51dce10b421589ab36c20d344d88fd51e4624f4ad189ad02fe6482db0c30d1ca2393c81692491daa132c7be9b611e4624f4ad189ad02fe4dac99c8f73303e0a1c9d584d524356d867ea89b0b6bf0c34daf579993560b2caa499292bee39dcbcc5b5f8ac23944727902d102a26c48f689ab2e823f5287fc2cb22165ba40a590feafd30c3cbf45b5d8f3a5a9ad79daf313696d6e4da8531267a49dadacc9ab010a109c0949234b6af0b3c1609252b6ab26ac2159554b6a7021cb1a83b29d2b3a5474483caafa35a0cbe850fb935e0b0487d55b7ab6e0eaada8ce9b2b6e6d12da7d2cb135a2f345ea9a96a88b3034a7f8c272889552e3d3954ab69b3964729809520920f2ada5ce891d1e0eaada4c9ab0bba21a481b5b479362220c3d8878724b16d1674d8e9307556d0e1039364b6830b3c103829124994e969d28f70b67f0dcc18c9282b67b0f6404a811924e56cee29e83d0b6733d04c705a6d9dfa69b275ed53b1d796cde4d580412aaa4f0ad9ac14d059e010c35681beb667639c4df4e6b83d239ac93d52af9ffa4b2c5ea9953181e4abccd390deb663115422993dcb65f26cc18c84532e616cb66e294ada31a52b2d95cfe92c4d6ca64da881524016c9e4d691b12be24ce2d92c90311e96c8e0a9827504d2099c103936cb64336ac45f8dacb63f07a401d998ab27f4dd4c9f85af0c79509e3399426b63b4a9c7ba5acba25e442cd65598fa566663aa90cc192a41501e6939406b63711447f25b19879226c47df8917214d6c5e3c19380b62b26d482f9200a80f617c9729406ab671144ad95b138d664d0ad5bc081246d515e5ef8be1135a515cd5b5b1182a6475aaabc9b50d96555ad87c543013e44ead86c6cb240d6c2e4da881f22796c261b89334b36b21b440f99b4b60f26d44ba9758b60b4124ad35b03a34623ead80c3cb215a4962d7fc9b10f0e223c92c5afd936a158c9f851fd935e0af40ff91fca61b301460c90dd26196bee4d5808905965bcac1bc14b306e072286fcffd25962f54ca992c321be65b460292b321ba4ae2d7cc207041a4efad7bd7cd2c3e3dc2d03d195340e370ad7ad3b509961302ac3d5871ee56bce2999056b5e326d44aa9200b5df421c9bc5aeda1e25e22d75c15f23516ba6a988f70ae93202cba45a0f85c6683a75ecebd1f756b9e39b924cb543467cd505ae5936a4804902820728596b8e3a486cb35756b8610381ff2b456b7e8439200b5bb26ac1659a10b5b702843205ad9813a6a1ad1ac81534696b5e86092e2b5ab442cd4e5ad38dfe4982d68c2ed2331) (ReplayFast.packedGroup 6 0x46be8d7990aa7cb4f949fa579f8f6226c29f1c95727c56fce485895137e551b6a3691f901420b742a182649d4f3a9cbcf5b0db61a26d2d42c9af0d366a12873cf8321cd5e364a8978ca80f6184a035adfb5be26d2bd2d1b1378a5e92df9c741241d4026188839b201222b2df8c7b113615df6184977cb36326cc3d898290f0e245c9ec886311f666c49325bef8a3e081404483a9075a552476d96e8b13f37046fb989eb48326bc2b39a40ad6b1324b5a5beda2626e62b62cd9b2d8966ee79a99bab7d73a4c7448266b7d33a6c7478266b7cf0c441d45be585ba467c8fb5be384ea079490e5be18bfe18f2a05cd472892502aaf1cf9b2bc56f7e41c883b0c815b166cf96c4b6f744c47ba85e50c8161de39b987736f56f7635f895724156f6e18795471dbe5adadecd93d2a8d6f5e0c985672d8e51bab62c9b31b564404b625bd5861a0ea2969c9af1fd21b2c969517f935a0b8c8bf5bd3935e3fa43a491f4b25f64bc4d75bd18352069c91852578a9e495a90fd6fb2dfa487ab7cc30b2df1557e29183f32abd5b9615e96e4b09b26c448b984cb79f132cae45bcd8a3e0df41d45bcb840a658ade4c9af0e625f0c9265bc7922e5b9ade2d1b11cde3eeade1c8891f2d6f068fb8a5523e96efe5019218b77b021cdddc3d907596ee67cd8fbab76f081c35f911eb76b132cca154e5a7ba53947b75bb3a016581c1d85599935e1afcacc9a84b76326d4dd7c81f29b96ca64aa9b28a82f26bc8cd964f282d6eb61bc88152d6d59eeb3d8f6ea54701fc9515799af3216748c25799af325ff441498e0b75719dc4ab88b2b753021cc94543f8d3650fadd3c8212c496e961b9830d075d6e8e48b87b12dcd6e8689a851f24156e7e0ff82bb22496e767288e4b203e14d41e25b9b901226c2dccd281205e4944045842d075148ae856843910a93eb6b9d8f72ae735ce493556d1857a147c10696d0b03f083428f9548b38f1d94ac653ab8d9e52729fbc9ab10da4fdad73c207043240eac1bcfbf0f0e0f228b4c9b50d7225dc81d5745a0aa46c47379460b2db0c24b7c59a7b34e65b2dafd2af31fd638e05090250dba1b7c9e8506d910641b2dc6cd512c795e66bfe9524b6a3027c9e8558b8d7e562ad4ec27535395fce81697f31edd565eadb83a91db63dcc7298e8f22196e4e7399048b72b21f44e0556d862254aaabdd57b2ada6e542b0957b0f76574c25684bd3726565c28084f10a0664a4adb9b5107aa26b4bcc82e922fd55b6040956d205955ee2b09b952af66de44d8557baaf613c4dc698e30ac6158428083a9085a6d7c4d78829105624f47f4924cb6bf3f544d8557b8a0613c4acb9b8d097a158c4d78561372a132c28085490aaa1cdcc3b957b36f226c2abdd5b72af64122dc6d8e30ac61584dca9b93371a132cdaf850109f2140c2a48555010255b47b780392b920d5421683992e8a3b4c4d89283103e3f52ba2d745327a45a2c71c4bd372a6e4cdc684cb36be13e428185610a9215542b198e3061e020450f956d1ede00e41ab9837099600e4043808901165d1443789b1135e1b2c4d6804d267249ec39b9ae7277e0ba4ab486a90e96434c7cd902f136644144bb90d0b06f64f48b458e3ab2e13c428185490aaa64a4c9e98e3136200fc28184f12b2e64a425e8561372a6e4c28085490aaa6de4adb9b51061e3dcc14389ad2f3213547d85169935a027c9e85745935e1b2c0438089011626c47ea88291056568cba289acb27b09d4c9e5799935a3dcc99c8ead2b09638edc684cb2b9164f613b993d06c60dac7b95b95aada26acdc99b5f372a26acdc998e313596e56baa8f6eb7276e34265959709e2140cdc984ad372a395c01f9799372a394cab69b8d007e3954dc984ad095e158c4d785610996565cdaf84f109f2140c2a4855522d210b41ab91d906d649ec4d894cf23e222244d6993d32524f44045808101423dbc7bb918520be1b4c94b5169807e132cae489b11cfa45a47ea927b23e2417abccc9ab2b9210ac0449798b72b6e4c25684af371a132cacb84f10a066e54c1b93ab007226c42b09b5f0a0213c48b48fd536f2417c7bd99c72092607a9d5c5610ac6140c2789597371a132cdc984af095a6e54c1b93ab095a12bc2b1856109966d7c28084f109f2155476c956d0856572476983611dbe26c48398fd50f5a6de440f882b127a56dc1e795a301024c1c93d89ad1ede11140e98fad01b648aa9d5c9b12e2626bc44490731faa1eb4415893d2b4649ec4d681d109b26214cde581f9ede0204adb5b97810e6d44c945685902a5a12c1bc9ab008260dc2158ed8b06f26ac02082cb306e5ba2dcadb93095a12bcdc684cb2b2e13c4281842d372a3b641ab9b973726158426589b1095e158c28084f10a066de44d689af303e4eaadcbc9ab2f320b2c04198371ee56e564d885610a0213c4020803913566de4dc899c7ab2e6d7c27885031cba55b47b78081338d6e4e2b185610a0213c42819b930f6226c2dc9db93127a54944d85b93935e132c4d888892a4a3e5c42a90f5105210b44d6817f275607a49b5803f2b464e9c4d59805011248d473690e4a75726bcdc88e5d2756467c3a499bcb72310b482495b70762021cadd5b8fa65a66fadc6c7a70ac26e34a9289b0b71b158440a9b8d06226e3c2b090b713616e3e4d580892a5210b442a888913616e364808561126a))))) (q (q (q (ReplayFast.packedGroup 6 0x451a726c1ff057a52e2795c8bb116e41a2798cf311e561902dc7c3b1085a106c42951d788725d7a7d4cfa917be4b34a918bb9141a2f82957c9b30a7e26127ecc0451fb161de3989876a0130e74804561fac32587ab72c0c92dc96b2e7279acab6271d24d8953a5a1e24e92cc7d98f21bd653e7e4994eb32705eccc95871901661c2c21d84313555b5636596d4b6733fa4d9c54e5a9ca26aa7f6cfed255d6d7e7f69b5eb6576cac4d75abdb57a26ba970c81f25c1594e77f9652b217080cc85584d9df66132d87c975361d6a96d5289acab6756cc4d95249a49226b2d3fda7f135d6a26d4489b4a45f48bc4d55275a4ea26bad3dda7b135d69ce2659a72b47310bcd1c5a11b42226aad10da21136968bed1789b4a12342444da5a09b41226d2c5cd8b91361682e3a49a0aabdb57b44da595189966542937d713123d42ee4da90bb24dd46be4da920b14ee4802de0dbc1135d61f64a489b4a5470e0c9515b3d810a6cf29d5c82b2755589eb1389aeb3ff1d44cff58a9902262a2c6cc81131b14a667249298abf320a4afc540ba8163512ccdd99b30f95b6e04395b6a3575a044da4f679cae394ca2b4eed9cba3964a2b5855935e1afc398924cb81f44bca42532980824ca2ab9c9ad02f652d2b0fc6a31fd21a847cf961ea46f467c3a48264b8137024207840927816fd604e9bf5246d70264d89c09066e26b420784110f7655cc2a185350a7a26cc48b977911e6601cbb996130d46417cd778949114a4aa2ab9c9b111120cdc1998339381226b41fb840f081210443dd9573122e6e8cbbc88f309a6601cbb996130d46417ce0799ef30aa26c448b88f3300e5dcc77686bf0e624db448b961311e61a8c82f90d910c65de47b391ab111205649eb96db2b1646bc86d91d704ca1d14cd64eed9ede02748e75855a6d64c34885990b29be05640a498551dda6e3caab4eeda6ce4f449c9919f05d64ce47b993b30386583c90e953b068a0b3491496b71dda3ec2e07c33713621eec4d6957337465de4269833306720fdc4d58041135667749a58f6eaae70ccc19c9c09082255cc20483f7381e26c419b8e4d066e1eec2088409081e26b4e048339066626c44d994f93056057c20083f7265e0b2c02094df274267dccee8f7b1d4a3a84dff84d30686583c47a948903d20794351905f362a609c36997dd26720c5c9128ee32a7e4c7cb5b4e4d935667bc98694d716661eec208840f135a702419989b329f260ac6cd815f1b5a33846668dcd08023dec7269397029205e4cfb97bb0d463fbc2d896d309a64cec93d962927264ce2bddcdf71a3a26b4ced8c430f76417c86c98272f76431c86e89ad28962f345dc952317aa654c0af93452c1e4cb416691d716925f8c6de915708be3fe2bddd6b72f765adc18896a32d36661abddc343068a5eec995927b26c6501aab9cf6f013a473aa03c1e537214c3618783d52d6d63fe41593fcafc730647f992cb259a4b3c60992d71ff63014a22995f2a3e33bc96e97e3218263fc66a930d1f8245e46759406a9f3057c4d7977324fe0b74a86809d246e08cc1385c0f866e703cc7689b09ccb222c48a909cb81f0cdc4d69c0f1cca26bc35283370f763a7a732c7bb032a3a7ae07c9b30a7a702419b89ad0802103c20484110f765dcce078e6529f2703c732953b066e103ce0489ad08225dcc4d9815f0a7a10043dd9573381a3a7ccb596911f7e49ac4d896911f7e20a47be8f050a7a2224a018f232f125f1c9d989ab08b21c5cdff9b14b81b26c420889ad066e702420797732ae61eece06905f11126cece0484112536103c4d69c0f066e5dcc73295732f7626cc0af853d0f763a7c350996b38223dbcdff9b15267a57d2a7cc9b524de44fc99e890111ea1a84351809d29f248dc94d83a113564a24af59788b6775e244d55c0d8d423a7ae08cec91d9a49aaab9c7bb0d463a7ae07c347081e70244d684110f7610242008337136222244d99c0f2ae6057c29e83f738220cdc3dd840f381226b42089773081210044d889b3381e55cc1fb8ecd381a65ac4d693451366057c29e8fbb233e6cec18b9339012e0f2ccda9106b67722244d997eb3676207ccda809d2766500c4d58f6f267a16c4d6f908726824c6ae08dc1103d24d14cb5946124d6025c76483cb336a26acde8929b31b57046cb590e4b1b74cfc7b75573935a5dcc0af853d136a49bc89f9b1b267a5c4c7bc809d120248a47dd88f503ca0bac7f487651362146c791957323dd703e2079c09135a1044bb9833707ee10243dd8f771362703cc6d86a13821703e4d888891eee26b4bb99c0f13623ddc4d697732782704c444893d3815704ee098889135a26cc0af853d32d63eec9a4936d0d420b3c82f81e9268a5e24aaa933928c26aac27a83b0b82765ac8725c0f936a703c368905f381570464809162b81f26d444489ad1366057ccb58fbb26924db435082cf20be5e244d5808924617036cb590e4b8175e24af75c0986720ccc8975c07840e44d42799b14b1b73e7cc6d55138142544a829d713122e26cc29e9052b80b010c9185c038096046c08b5c01922e624ade8c9ab010a6f4492a91b121ca04accf45bffa26a255c0449582b4fb245cd3e5aefa0be6bbadfec9ad009641d473c8116b7f70f54b5b8ed107996476c8e8270b7f314ec29596eeb7ef4124bf55bf587420f2ac85c09d239d) (q (ReplayFast.packedGroup 6 0x6ee4b325c93854e0a74e495c95b88226d2e49c7bb08225ae44da851f2185724699e8e83350d413e13a904ea1bf512c86f5c8f9e827062e46c91733a5722e2a1970ab9135e949b35c878f627062e42c69b35753b367668e691edd71fe3d89c7eb9074124adb5c81935a4124de2804b09b64ddca745c7fb70a7062e3ec0d50f7659ac9908f7d3815560682f9580b8f754eca7753bd8d464ef2a03c82727d953460a994d0a45b04ac0429234b387207cce14e9d86ba10b474e5843a2ae610a74ec359008a3a7492855b9871a5c7ae39c5d12d2571be3ce9072b147628c4d858c5b18a3dcaafdc03f2bf562c62a1971aa2131d14393553f8f626f0a9afd19f05ba4a82879c311116971c63dc8fa2ad672f344d689ab1666535cb595633ace658f47fbcf9d1fed6f4ede99b88a1d326bc34d90e8b7770214ddd55cb9ee64ce401d95ca9e433ca431e8f211ee950961659121284a572ad91c7a71d3d568edb681c0b5c348640ce8fbaa87350e44d95599905220ac4d793a72b31465e0ac97d6b8db0c449ba88aeb6534dcc4d95c79b8f226c27f0cceb328a3f8467c5a71b4e265cae3cc7bb066e5492c02c9ad0402080c8168205040e6014e3c8f6f3652106c186901538da6014e3c8201202a080c7b7830d083626bca678207277e3df44d68205365e5a5c9b4930d07b2465c101820138f23dbc18698051efa20acd70983b1355465e9b2937937aa022c04491971356568c8fc80a10c5a18c43119b232c66455c7b9884b2a5a0dbc81e5c6d899605fcabf936b37b671b489a9bd5201608948908f72b8db106cb5b820724022124e369345038a0b3c113997cb8f360144d68203040226bc7bb8e4b38f20de440a882b1052417ce3893a735c243ccda0919729c971e6c0282010406283c102820738f208144d78207240225544d69805226a0804101902d09b24d7c7318e5f2a7e4424c58553f935a397c20d8197099654fc76c9c1726714d7e4d6815f09b2106c0cb8201040640b4103935f20aa48a44d582eb26da1cdc167927d099600e4a32933b27861034e37955f38e571e6e3c8889136171e64d7920112aa106c4d98371261a44d4e0b9557240e150c4d68197205a71e40248e631cbe3dcce3b91092b7226bc88490f2ab736c8c0508371083626b40cb8f772a7601247318e5f009a18ec3208f731362467c7c1815304ce56e41dc975f0a9e156c9bb91b12e261284ae4835531720e74898970d245971e620d9c1706e24c344d6819738f200e44d883711366065c4d787b1351a128c42e936b280e49eae3cd33921c971c60cb84cb00724dace38904938ef132c0f2927ab8eb36d494bd2f3365956e64aa91352b6e56e404589ab252e44c47b897fd276171ce1f596eeb00b6014e3989af135a60148978203350608144d89a8d040e5a5c4d684cb007249ec9a29c7106f258b2e39dc73135a26cc1019a83141e081c40a89ad135e20a4415837913623fa4bbd998126924c34a6a94b3012e4ce2e39d62d136171c6e37933b044e0894adb5c6f845208acadb5805935e26b41038205365e5a5c4d8830d040e6a34dc2977b300a4da4e36817f268a583ab4bc8152d2d3d6e92c8f5b24855d164d689b302be1364d97809735065d12e36c229045654aae35c9ad032e0134d5250f1a1e22152e34c42f2d694e0e9c19a30a947528cbe25c67911e3e62829c917136626b418c90529f6726bc2b18fb2a17b14c485e588f83160ceca324ec3823a04cc761988f0c81719607480e50751718e3db88f8b8c317b444287490c7d717e7458e9704cd529610694a4b8bb26b426e815f2dc558be365962eb8b720a4415905f23463fbae2cc81f31b563de3db87b931ed69bed3789b2a0db41b44d85c579ee21e04bec5c55840e1afc81a594382f6650ae29c9b3122e6622e28c31707aa0f22e27d7a502aa3dcae26c8890f3a5e22e25c9ad268a4124914814b1cbe071ae24d0772b55711e044981eb88b14c41ba9486b8870dd49005af1936a203cd785c4192ae46baa3fc34128fd6ae619b9ab8a33726d48cd91feb87f1144afa5c3d839651828f1c43d23c570ee265902d28dd3eb626a84db137d6d363fc903cb7276e4c1d65b0f8a8625dcd879b4d1f5970e604f9484b86f132c0208ed8b86b44d4278920ab8670e1cb8f5c319b5622e46d65c2f8cee240c7a65c2d8e3a46bae15c0a10bda09a2e14c4d311f5709e2d68fa2b84b26cc48b8ff0ab87106cae15c239dda539ae10c8b1029a5d4ae0fc7b30b3a608c7d15c1d9d164f42e0dc7b30f0e220c48b85b124b1706648b88f2b82f0dc4dde5935b26a0992e0aceff1df6702e48b94a8b82711ec7dd58db92ea46ac52b92069fc365147f087ff19ed6f464d782bd2866416298dd63d218e353ad9dc9af286a5d42cebc09733ad5c6e8a28ea92e3547f64d791fd1416545ade9d17f37a562863d798a0a3ff26d48ff913eaf8f44d44a54f23922e26c2c77cf9b0d0663bc4d6526b8c9e49ca960c2bb258166f610299bcb81b1afc398936cb30f2474cc35b5d91126d729b1d53b28216dce4d5902936e63dca995c55b2f75661e449909ca96726b426c94b2a2af011481757e38a6a4de4b14d05f13695eee21b9198aa7f49ec72f90e49dc76e144d857dda8e23dbab3ec9b529e259f2752c9b520ee44f2cfbc5cd0bbe47e2a37c17f28dd53e672d8e5303fe) (ReplayFast.packedGroup 6 0x61ce269890322413c2e7c18f0b0c9261cc3a4910f029609d4274825ab0e761cca9d8f1922e262cc940971322421c5426988f6ac576754b1590aeb6a707a4c825a13b6520a74149851f06fa684cb028ea12cd63b1c20d9b52b427035406b933d13660a9c14e9a1305460a64e148f852cc272a47b95c2981aa035c99e89b33852245c4d85ca99f3672a2e14dc2901aa035c99e89b3054e0a74d09837d0a3e4454bfd88d924ca1e1c4d857fb81a60354e518ecf05460a4c89897fb39466ca414e829323be603c0458255029a607c41a99c4aff70c3cbfd87bb1d9a23e4d358ea130ae6e62bfdc30f083644c44d8983d0e361c4c8b19b9909a65fea8efc71523bd70a606a80d7267a26cc153829d34263dcce148f9b1f9e26c2e14c299053a0a8c15389ad01aa035c99e91151366684c7bf9c292eb2670cae1c0d501ae4cf44d980d31d9e570c9ba57598e365b4447b55c3910a4fcace1c9b3385249943c389b0b8535c4cde25ca993661dfc46b92652e266f1276fd6b731e23b7cda99bb31ee639c4869581f9d42607ce5480d3019e032cb278f7d38524cf488a89b313626e9cb495c29936a207cb1289b0b95326b414c9ca9136a207ce149135338570a6e5489b5103e70a44429ca9136a207cae18ea11d9e26b414e8299081a59ac7be9bd5047250b4bac87190e3a1b4436990872d066a3cb679800b85358944d856939fd27232b94d635010e6ddc939581f910a3b3ccda954b0f4e26d406b80d52cd65e2488a8f7d10423fa4e4f59c384766b92e54cecf054e0a74e5480d701aa4cf488a89b3342626c4e298917391a1e1c7e7871b24ca3cdcc1e5ca9b95210b4ce1851f054e0a748614e87a5f63f6ae54db290a3e053476789ad054e0a8c14e82933952391c7278f791d0e3a049a8981f04b256dc188830f36ee3dcc7bf96d111625ca43508e87054e0a74b498f7f1d0e393c72388851d9e0a9c14e82993852207c8cd5c29877e3a0c7438885227e4c74bdc8f9b1d0a48dc2f690832c5d5a4ece183bf227d5ca6442960d2d065ca48cd9bdeb9536ca475089ad054e0a8c14e82931d9a72a47bb8e6106ea147c4429693062226c43d89ba72d72715c8ff86a11366245cd46918738524f0ab49c355094a134c4d89ba722c61a84b065ca99d42147c153900f1ede445499e8f7d1d8e6f544d996b7011672a4b4986d3077e4252e54cfe9391a26c28cdd19b136662449ec93750e8a4fcab68c4d312064daacfcc8850e361c74350960d2bd617a4b49909733f1476ea7e91dab9473b3cd94829d0526031406480c101da03ace518f950a3e5b447508f6f203e6f52767db29053a0a4c4d580c501920304e518ecf1d425b42767c9ab018a0304149829d0192728c7b78ecf1d8e72a440580890a3e55d2e54c9ab31ae26c2e53c4d300820d52e52c0890a3e6f52e51c885136a207ccfc931d085a60648d7913501125d4c7508f6f1d9e6f52907c8ff0e7a21bc4a8920eac4326d43689b06b36326d43699b0ab927193443f863eb6536ca44d65ca1aa765c4c7dd5b29b652728438e86bb0d7a724c35986bf136a0a7414c88852c1a035ce4889b3391a26c279fc8b5149a22c2e49db2939421af435d871d39260a6414e9ca10d661afc4da8f77392226cc48b89b0b9275a0c4795bdf90aa29d44295b29b9421afc4da86bd0d761c7438c845d08b659acb27911713562214d94968310a257acc0085b113616ca6b418854a1e321b48785ca1b94226ac06480c501826ca4e4a933d13666f7ce495c9f8f4e240447a5c93b91a26c2defc6a10d4657aca9e89b0b65344544da9b07103e6ca2e50dc9539426f7ce499c9f1366694c79f9891336226c2defc2a3053a0a642289a0b135a72440af8e631f7626c4b8999d2b943727c35086a3110a71ccb064e8fabd65892da5d00521ba4ae2c72c6a131c9724ee4f888538e6724cda59a0ab9272214e4a9c9f3926721433b89030e8a1d3474787b113613a3ec15936110aa1144431886f136642bc4878e8eb6971a84da54e8f916625744e05c93b93e22144d69c73392a0a7414c9c93019e032ce4889b3222a3ee47479613369623cae49dc9f3926727c44289ad38e67254151829d05320c44187837539423e6c0af89b337be19ccc26960cb7bf26ccc489c73110a5ee4b41960d10aa1a8c431886f34a61d148579bdf2a39724ee49842d305226c2e49dc9506ea724ce4f82a3052672547ca89ad110a552cc78851f2c416d2e351960c9d1f1ec44d85bdf921e5edae50c885135a728499c91b120ea26c4b89953b2c4a1ec4def9258b9433e54e508e8f1d1a13a41364e8f9d1e3a247ca9b4b143e0eb2e50c26504de13a4dbb5c9d84ca09b47469338ac430ea41d8900b1dbe4ce4126960eb93f724c39882a305320a4c06480d307f610344429c73393e035406b933d3929727e4d99c9f13666c1c06a80d7222a5884e4689b0b93f6c1ce309b49393e1c6c35086a30d3658647f4863d0c7e57acbc48f7d2b1a54ec050966b062247947538ea131e213a4e4e5c9f81aa035c88a9c8d13615886d839c73081a0fece4982a305261a84351869b2c323fa4c3895eb2c423df4ac699c7226259ac1888f831d4263c428f9c9db766583ae4dc9b3111e64fc7f856c181920a8c1499157308606fc76396c0b9333eeca9d863cb92f0c3cc78589192fa1d3448a9890b773))) (q (ReplayFast.packedGroup 6 0x4974cc2966b11b2150ce3e871b38020cccca8830d08363e4cbbf971ab8fb59ac7be80c91356034c89880d71f92245c151829d05320a4c89994750c7e16c405085df210e71f47f4941f32a20534a87977d22196f4ee4d80d501ae26cc0ad9c1f2cd53d6e81189b4a73b25dc3a4939d11a1707e186994eb93726c415382a3053a0a643d88f9710a221541bc842d393643d44148fe9316226ccc1294371356483c9869c1f31663d6c14e939b0f623fa4a1b82a327d2593c365936907b26f4a7adc15f085a4c3443189b10f623eecde2953b228e6e447ad969d0d964204dd05c1f8f622154216885106f23e5c98689b3304a26ac87a88291fd250dc151829d05321cdce0f982513563e6c8679798b83f4184e0f91b1378a3ae4b6c9087228e6e4486687270dd66e82c58c9b10f6243d442888291fd20de47cb885505460a7414c8293351a245c92c924532a23c7489e89b1122e6a34ca8842d0d7e255cc59930d26d66e4428f9ba134be62c289ec42d06f262cc986936b372241247b99135375a3e04188937530625fb2e4dc37927e14e7646b939ca63b408c4da528f88665faa88cc9b30a7a5d1488c539d91b2622ada6c5af36994fbe84392069e173c2c15393ef135603249ce928f263a423c4da531d9366221498e908f360d4a3e78582a7053a207c947539da7de60944d553ef9e160a9c14e93ef273a70b2e27c15f378a5414d438e8d389d6006a9d863ab04700fc0f481c0af3f3acc75b81c49fe3057cd4382650a86481ac0fc15f2a76728482a88f2a73b4e74c0f89ad27de057c7f882a3053a0a6440f88852f3e21744d898230e321c7436986d1307a4ec4c008f70b04714f4132826d01423a34c118885103e3e149d897a52e261364a1b9a630e36425ca035823b07a44c438d8641286e608ac00c5b130014e769f78f0b054e0a74069939d13614fbe14e82a71e164fbc4da853521754fbe9f7829d054e3c2ce4d89b3110a4c74847913cb937207c94753ef9e160a9c14e93ef103e0a9c785908f13660a9c14e8f0b27de25d406982a30532481489e894d12a21c64e4d89b0b1b7636c4da4e6bb062565445a84d3267557d626984cb11ed69b643189c0b75f3c74922581f854e3c2cc0f908f375d46fe34d8726aab31cc4b6a581f853a0a9c78589b50a6a42eaaf4d5e91fd2694a7f8cff1136140fe09892349fe33fc44d580c9207e207cb16503f9e160a9c14e903f1e160a9c14e8917303d40fee1690bb1366150c46c903eb03f70b44d94ff193623c2c153829d1fe23c2c153829d385a3c2c151994b053a0a9c78589b1273a034c06b80d5135a3e0c1518299052659ac7be981f0e621afc9828957392a5b54aac9505048246fac0fd81f1e021a843689a6d066657d48d79135202a5be4b7581e92966434c8dd8e6b2e09607e7be939d135a3e0cc0f9c6712f21b2c2d895b920ee4d94b2c9b0cb03f607cbe596d3135a52cc99081ab28dd5b4e1998e6b0e3a1b4c84391631e8216c4b6984d311e64dac0e0971303d6079c48088ff1efa223c4d6815f1f7654ecb4e8ecf230e1c64369945d27f218ec7a098e10c9a02847c68265290a14e4184986cb03f4e744d6981f23760ccc26c9b289fe326cc46c8787122e3fc49328543217539ae4d6815f1cd6150c53b942d1d9e469c13c82390476137426b91bf264e5b34e514e6b935a057c7c1918703d26f1486995f51cd64384b905ca3a02a6f52767c9ad0a8625d4a168ecf04c9461eadc96f937425baabe5d1bb035a52cac0fcf7d273a5464d0a981f0e3a1a8c7f49077280e4d94be5581fa73a54644d6833336525c849b5981eb65354644d6815f378a607e80a96f92fd9438638e86a10d464382afac5332be94e763d896251f9a208c81a5c2d936a14cc85d566f8a4a59ba767ce8d364d6856d0a89b4a72f05649cb5a13b4265a0ad14c67f3451684ebe19c72a4c735141f68d46b93726cc4ba888f0f0e661c9f9993f3936498c4898f9b28f272849fc4f0b9e1626d4d0980d3103e58944d84e819362223ca065815894a6052d09cf0b136a207c4429a131d023c2c4da9baf110a207c4d682a3053a0a644258ecf226a4d94e16920523561c642a189b32d8e057c479826539424e72767cecf10d2607c740884b081a0fec2088f0b136a66d444289ad36520a8c14e82990526461c12d82753946453c4d8940d13665b1c8dd8edf36a656eae51cf0b136a6ca414e82931d9e21a4c0f825b04ea461c74083fb082266d44d69ca31d02212cc1596c713666a344d85ca3b6a6728ad09c85d0f6226c2e51d5bb31e13a0678589b5103e58944d84f0b8a3e3c2c7409ca31d9e684c1499281267a11447bb80cf33f2607ca9b84d322c626c2940c51f1e163a04e5182932502208440e8fe9303e570c25295372229570e4d99c8d13614a06d09962513613c2e7679a131f29728ee5187b113613a06d94829d05263a04c0f8254b9471a6c48188f508a226ccd4689b0b167397472c814b26726412d09db2905460a741499a130a3e60e4d94829d0a3e0a4cd098e5d1caa62cc767873705260a8cd9489ad342661cc06a80d7267a26cc069911539460a7414c8f0b2502570c9ba874d0e8a58ac9c458b3b03e442c12d562b90e658aa940d8731cba39544d99155029a4a048aa86711f0644d427497f9116a443cc59876731525cfa940d10b04b5) (q (ReplayFast.packedGroup 6 0x2154428886306f220a47f496d5286e23d4396918123a65b44dd09b90a21b1ec44d85c85b0a63c744d9982513561d243659c84b0a73c74153829d27dd590ec15964339094fbe4d989b50a624242a8dc73d2a3562267849888ae435e7c7549366a1bf2f344d68bb921bd45663d99adea24f1b2c9055119a26a02241d45c1388e2704a8b5d0ab13823c9e4a6894aad833dcc84ec30f244d3a7608281092f35591e40a9646a2df3e5c43487b91f3e215ab9ac5352e693a9e29a82652e6a66b278ecf1d136a0a9c29a9a2e9d474dd4d375379922e6994c335799922e1ec447c59858f4e3f92c58c097267141ee481907a9e3b26b478e80c931613c7678e87bb13566614bcc88b70a86235c46c89ad39360a8c14e8299052626c49bc879f01a644c4751966b1d8e3a9ca9d91333866490438d871302a645bcca88e9c9d4f726c4d5937905260a6414e82a31e166614bcc88b701a63c744d8879f11b2235c8988ea32cd63b2c76380d71f921ed43d790870f7622f42a18ea7393626ac9bc829305320a7415199852f3222dc0698f1d13621e7c46c88d722623a8cb358ec701ae3f243da87af0f7622f44d6871b0e2642740a996c126ea16bcca8924110123a7284ec9ab12ee150c1328fbb01424272753c63f390a51d405085df1f020f141e48fe9283e4794ca883f5029a0d74b03960ead831c4c4d58f8108365b0425298431f26022c2ed978aad831c4c38d9087237623dc26988a12d82172ca0f4ea3935625dc2a18ea31d4e70cc050953b0c7e3eec38d909d8956427278ec9ab330a25dcbcc88b70a86235c46c9c9b05460a644d89259248a54ec78e91e526ea4de406991311e4e3a8c7538fbb014212ac8b5863e9e4f034c06a966b1d9a3df47638f2730a270042ef91189e4f69cc8b783591d3a0d740228713085a3c9c89351198e3618fa9bcd8b1135945ae38d88f2b30b726c1518299330a45ac9bc847108f63eeca9d9258a6f326b49bc9c9b2f32661492e8f9b22d6446446b88d905460a7414c9159135a034cc585159a26270cca9d8fbb095623cc38d91590c7d4de64d580c9316145ae4d6916b316142664819098a2d7726cbcc91190f76661446b88d905460a7414c80c901a626ac89889b122d649747cd9379386646eca9d84ab1f754de646b80c9135623640699a61226226b4151829d05320a4c7cd915938664e7431f953b0b5e4de438d87131f764dd4b9096c10bb64e1a8b5c47108f63eeca9d9c32a2334464e4d998508ea49747cd84fb135a0a8c14e829922d610341fd93ef2ec74d8498698b334e64dac8248f73273a021cb879a5ea7df213c3db87b927dd4466c5889aca1371e9cc28570ba26a5c2c85292049d2b41247b98e952b6d661648b89b0af335e64cc288d1122e26c2cc2c977330a03244d580d32f3226b4e4d82a3053a0a6414989b1122e426cb63847108f66bac7dd80a12a7618ec38d909da13a23dacc2d8b1135971f698698c6af3326b4c58979938fa6614e4d91192ec63e6c151829d05320a4c06b80d501a626c4c299a6f0d961a0c9be874908e24cf48868fbb2aae4a747a0585393623e6c4d6939d30a61c74350869b2e35614e7cd9367273a26c44d688f711f612ac3d78fbb2f4a614ca9d8f85386644c4d1496feb2132554c845799b8fa726cbb18f9b05460a7414c829312065e6438e86a10d4623a4b6c80d322195e66e4d97631f360a8c14c979901ae035406989b1392225dcd3786cb34ea1d24b638471267a481ce47929d1f7572464d880d301ae240ce3e998539364464bb18f9b135a0a8c14e829905264e749bc9159213a4994b639c9111e61ebc3da908722824e1abccd8b1135944364d689b124b254ec7dd847134de4e74b8dd6ff26f14a76a9d8f24a13b240c9ce89ad13624de47c2909d11fa23fc4b290db0c8218fca9d85af0e321d147dd96ff270e53f42559a292c2621cc7ba87d5253971f64d680c931616616cc289aab1a32404c685985819262c44d65bd3862239aabb1c917136170ce31e8641014248da88cdc9b0a8611d49328917136151ce4bb9734b937726c4d655f38a6257ca85ed0bd13693d6e4da853121756916d2289b4a2131ca488450238a8614d49055c9b854e0a7414c89b13936035406489ab20463d6c8dd937d28e66a3488c54739362726c7ad91bb2cd66a34d974f5b853a26c4e4d82a31eb651ccc3590532cd551cee4d829d28e626cc7ad82a330d65df2a36d78d2a9d5df606a80d7383e59aaa39c299053a26c4e4d80d31eb651cc9ce82a305264de4c35977cadff5bfc4d58f011df64e1c4aa94f10ba651b44a556ffadfe4e1abbec0d501ae59aca6f8fc92ef95bfe4d88f4124b25b2cb7f538786e2106c9865379a6ce4ce4b078eb31ee600fc0e09a7332a21ebc38e93791fd14e7613b9366a6f34d9c99c960f1d663dcc01f81c132a21c6c83a953b1e4a4ecc9bc8264a8e73d6c14e82a71362726c06980c91356408c151988528e61eecaa0986b2cd551cee4d80d3019226ac3a4947313620a741538f0b20464e74340938731163e143658977386662147ad80d501ae0a8c14c925934e66354a9d90d31f764ce423f847d2ec60ffc1fa8357035248f4b358e51383d4e1e4d8879f270d408e81189b49eb7726c153829d1eb63e6ce4d80d3019226ac4d882a3053a0a641499bd3122e4e740af81592136) (ReplayFast.packedGroup 6 0x1d249274f3b8cea3cec384870329fa22cabecc7790ec65f62a88c86f37bd40768de847720395cd6b9a809f02ba5442974cc25187549de4da853106ea49da8bcdbdf10ae2084b414e838f4e6f7adadc9b506ea6d6a859c9b5043270b2cd3d3ef111226c2a46c91121013a6e7468e9b0795646e8bf9b88b0672554c19571f86ea5c7ae10dc212f895d8e3be9a60ae433fa4be68e9eaefb4e9cd7153efa7de26c4d46977ca287127c8234f5ba22a423adfbc37137ed6ed61ba851f2b6d5df64d8829305320a7415189ad27de5df4dda80d3017a26acb238f5b2286298c3c190972e425e3c3d8842d10a20de4151829d05325d8c9b4991aae4372149a29721209225dc8b69b9eb2370564b275c8583d200fc89c5097b4c61ec487a4f5bb76a4fbc4d691431f7e3c2c1518299052614d41ba92831d3a0f549a283d9136247947b9803f22723d6c0e05bb5b76a26c2e1dcfe9391d621638e86d30da2723abf1cc0521ba4adac44cf0731116ed64d69bb5019226ac8a193ef0f06298cbbe8fbf1e160a8c14e82990526103420397eb2fc64d14a59988538755f8ecc19a630f621a8438d871d0d4620acbf190d9078a028484b91f8b87726b49a29721899644e4b90803f20916ed68a193ef14c626b4bbe8fbf1e160a8c14e8299052671fcdda89ab38767214c8d89770d9662143a4971f2919646e1498299053a0a8c6cd8f0b1a62450c4d68bcd27de5df4dda89ab1666512c5dc952317aa654c5a48ff332e6303cc8d99a71f52304c8e392cf25ae42cc66692db2f26547ce1d9c851bee6de4e3f84cb1a3a535c6ad8a6318323a0cda58cd522f233c4c2f92dd2f1e58b469e90c125d2593467096c4b90b1ec4e3f84cb14c61144c42972109ea6de41ba885526d66e42e1dc2a7211e26b414e93971bee356c6cd8f0b1a625df4dda89ab36f2431c68e8bcd1f5226b4a258bb92a462f54ca98c1316923fcccb98c0f238e4b3c96b90b3199a4b6c599991b334e5e4ca8f82a727de71fc6708cef25ba4304971964d37e2215443795250996450c531998705460a7414c8293370a23ec47e96c50a7a057cc0f9c3b390a3a12b62c42d218e3474a6b8b4928962ee48808d9b1b5662149788c192e426d2c66a917919d6617c69e8d532ce657046da96c52c7a45ecca28cf719f25d3ca73836f227a3c3433a904912ae71b4dd65a298e8a18fa94ec0c1222e40b4b7fc30d27a56ed69f7977d38fe450c53189ad054654fc3d8978f370a23ec21684cd376a4d14151932926d2445abbec9b50a6a0a7415383750a3e44fa9cdc14f20e957fe2ee8620ad8f147cc5996d137213d6e2699798af034124bc0978aa7df0a6414e82a31e16450c7df93ef1eb626ccb6389b10f6221441bc874929193d6e4d989ad1d065cc2a46c9ad09b214f4a5a9055268a54eca464e83935a6bac74196d8ad8f26b49f789b32d8e0a9c7ad89ad27de26ccb6382a3053a57fc0ad986a9eb7132ca3753efa7de26b47ad89b3053a4e6cbbe4f5b853a0a9c4d9982513564fbc7ad82a305325bfcc1282a3053226ac94e87b113615bfe4d989ad29ea6bacb7f89b0a7df0a9c14e93ef136660944d589ad05460a7414c9a29136660944d582a305325acc88687b11361443678589b3304a26ac06980d501ae4cf48a182a305321d2436589b11f224f5c88693d70e923e443eb87d911f223fce42510da21a3c743f2954f390a5e3439e92011e8e5b52886c74913624f5c7c883710d9626b491f953b21a64d14203910cad6726cc94e87b1136168a69f494f535d63a0cd1480d7267a26c43d889b3135a025c4d889ab2d6626cc4d6815f13624f5c29e89ab0e361c643a6981f11e670ccb89978d2f4a480440a9386ad674ecca9d90d3267267bc9c35a29936626c4b7fc7b12a7a0de4b7f4f1d8bce18ec3f289b0a287450cb548f0b1e3a26ccc128b331ffa6d3c96592cd182668a4a7f8c19053a26b49f48b492d665d34bc99c9b30a60a641519aeb1d065b648a1850506f2609c86e8c0520024ae46fb8dcd259e4b5c96c8d311b360a9c666840d1ab658b4671992aa287614c14c82a339363c744d99a29135a0a74d758e832db260949f489ab0142025c0af94f5228626c4a3387b11361519ea3391d108220feccf795470e3650dc9c397a4aa8f028404b89ad02be4ecc31f953b3942191c86988f929424ce42699546a2870a641518f1d136668a44d6829d35d66094a7a985313565bfc3d889b0a3a33f9474f9ca10e3618eac95c9b3135a6bac04b815f0a7a53d46d6951f19aa33c48bc92dd30b633acc95845f1b7a474467b8cf92286453ac95cdad2f4a6f14b47995d32555b66b3f8e6320a95bfe04b90f510a220a47f48855085a591c4d6815f286e4c34bd25a29b0a61b2c4d68f0b1e3a26ccc1289ab39360a8c14c87493452035c06a80d32d8e4cf41b88407241e5bfc3d889b0adff26c47c893d7390a54ec8699345221972663d889b0a21b4434237846d079d4436886976108e65e34e4c510d9f7611dc1e75c858e921b2cb4e863d0c9a5e34840920ab453614c78e89b3304a26ac15182993452614c7858f1d136660944d59c850e9226b4e4d82a3053228bc22a8453094a4604b27910d21ea2154428837910525b548418605014218f49b5953b20923eec29e8477079168a694e87b113615c6e2e893aaa53b591c36589ad21ea)))) (q (q (ReplayFast.packedGroup 6 0x73463d8982ab99f733415e8c05399607fc9bf9ccf017a416c4d65ccf96923fccda7515d8b624572e66cc05135e310c7fd9ccb25aa6d3c7fe8b350e9267c2870c45128dd4ba660c90dd25d1574608c808501f946fe1068749057a46fc36386c92d06574413b9a0caba33ff459a82bd2ba20dd4215808921c2147c18783a8b26f1d247fe8b350d66694c35086a3326d4b5660c92cf21ba4b52ae8cf972ba218dc8ae5ccba59e304c96b5cc9910a5832e63d02901f9630636898c0b98b26bce61c74933e173067d48c05259e304496b5cbf93663dec0ad817908b23d048cb9b26b97b5a3cd558352b9770b3c160924caecf0ce4bb35cb9a1d62204a055355a67a4d52e5bd94530c2539c77692b0b12f625c98a5cb5922e3f92e59c2c1342172c67cd8683135a0b748135cafb5b226caca6c527329969669599a58b43b3384675955aaecf107c199804120216dd64369bdeb6e726b4db99b7505d25d9c0259a1c9ed30dfc7b45cad8112147cac1552181126ffc9c48f6eab070844ac15a59b4b25482e55c42b12ae0ea41889608ad572404b5555758112560a8ccc2ed0a5e155c8cc519b809a3eeab67c4db23314ae620f92b8b387453c1a950f7936241c487b9244aeb3599433988bd1165615e8cf82dd277d69ae1b8930cab8705ecb708f0b2b85594603d808f06fe085cb28572dae5a26b28efc69b34fd50be4d682e9285d5fee0a3814f08ba48f2d82c375360972a6698917ab45b0c3c2659a2ca7f34fe44da53e392ae4f8c7ba8a5d2ccd6ebedd79258b1fb512c4d659d784ee0f64ceb5b178f3a20a4d8b513d93666cbc89e4fc99f9263f2b30c9ad2dde05fcac2565d936a0e1cb2e5c298a3e4c2ac6ec80b31b94c2e8d3957b08a21452c30d86119c24c2a942d28524695cfea9b9938a71310acdea572ba2c626c2b31c9b5104e537289cc2bb22716d6e4da851f36b558ee4d7869b2c75620e3679882af7f260cbdf596985da65a2cccc8c3118a4912b9dc95723fd565633895950eca3dc2764c3ef07d25bba92bc525059a107492b4ecf935e5314cc0513b866e158426054098f7a1f1491f5b9d88a2158c87e501f82fe397472c8e5509b26e22e13c59b384d58eeb1d89aeae6b0b2c88f50fd841a57ca88dc0892235642e83f9206ae33150c4ba90baa3b71cb48ed940aac5741247b99711079d57ce1ba95f2a32f5c4c26c88f2ab871594ced4f5d885a106cc145bbfb77e3eead66c45111e94fe62289c2cafc326c4bf0873d0e5a4fe444789b5013e08143d897c9135a6a6cbeb89b31f36245cbcc9acd1f9e5edc41f896b1eba69b442e53f9936a14d404f97e10e62081416793f92fc226d410295c326f226cc9f489aca7f30dd428f912527f25f2484890c5135a465cd4d89b3391a5e64c0384d32c565c64207841331563b2cc859848ac5760a4216930d30ed570e4da82052f916b3648e874d359971d6ae09c74afc326d416789af04325f840c485632d5d5f864da97e1135e0b3cae1962b21fa26cc4da89af0432041cd4d89aca1fb26d416790fd1359570eae189b5043214d4c7d809f05be043406780cb2e6a26cc4d691972c9e407cdce940922763b3c4d88fbf1d8a3b24aa58f730f6260a448b9245085a0dbcc7855c3a1fa26b2b15d62b09a626c4b05c7b12ef158ae4da89af059e58ac4da89af04320b3cb0581072b8614d4b9d55c3936a5f8444295c3085a21b4ccc96632e563e4c01f87bb06a60dbca06572b9f2a4124b95842d2d6d58aeba689acac1726d487e89acacc726d4ae199992fc210b47ca89af2ed60b3c4d7855905be08644d6817b21fa042c083964f02b241d4132852909ee139cb7783b120160fa499c5999afc23e544d782df04320b3c187830d3332598c16789af04320b7cccc82a10306061cb05901f1ed1598e825810b020e593c4d6966302b241d4132933909ee139cdbb5999935e4fecccc55c3936a5f84c1489b0aa6f10ace5259f9823600ec07e54a5a94a26ba940d43325495b9617196e4a0b705ec82d56bd935e159cb5e573d82325cf2addc0410996108c19b8ed89dbf395cbf450e19ffa2ccc21580891fe62d2405e9c472239577ea22995eaa8b0224b3490292a8a0fbcaef5ca38c9a22043205773aa1a5dca751cea313655b364d984511dad469e89f8a3320ad5a4e77f8efb2d256ca64449514b3ef20accfb586d8da20b744d74f8d82965e7c12d58e1a26a147cd2f53f99ca6396cb7556dba0925b6c7b95187a26a255c938525ba4b623ea767c0971d3609aa990c54309f661f2b69cfe911e5502e396873d13813cb67969374a8e7150ca3950219ca2392c4da84572041439e873940a9daf26b44d991c12dea3b5ce27576b85861534268976aa6a30e0c9a85a9988b26a62c9bd93710d25f4296ed2dd19c233babd1c5312f455f2e28b851b137d4b0e7fe92c2ab73081c50b924eae0b152c2ab89bea2830e1cb8c5a75b05226c2e48c8832a9955be4d6815f2add551e3b588d71e7d474610c924ea8cf3efcd37592b97aa654ad26da4d1ee1569e7d895a69d2b0dd474a52b9b8124ebaaf3c33b2bcd614e4ab9022a1f326cc7b99049062e0ec476e90f8b9376f14a3091b0ae230c5cb88574d8432531a80cdb3702f205f480c4f47879e0f2485693b29e3b42dc59a510d885660cab59c79d21b13e8618c8fa0a27b5c247b756c5935e) (q (ReplayFast.packedGroup 6 0x2f34d0c58fdb1fa648a968d2d12bbd45b68039b4b25ae53fc8b656c786ea5b1ad87c975361d3e96a658fa4b0bf341cc2f59f39a0e67cac2dcd0730b54b7668299f2ad4b5a9496e56cdad4a33c2a8fd51f25b969d6a8f8cf0af2730e4bc94fa99f523042ae6cfa918254b3e7d492cea59b4b346085b4ba59a304a803d2cd259d5306a609006a003530480051c9a982303a7fecffd23914b2e7fe92ca9fe73fcc8e4581fb03e26b2d8cdb1913653f268f58fc8afb35f647b85c1f9c9e707aaf4c6b32bd1713ee2789acab9705ecae54fed9fda6d2aba2c09d2e893b0e75f8ec2a6ab393c9aa5773aee626baacad5952de170fe2b09c3eb8af5ff4e2b5acb9ca66b2acc7cfed331d72c61119cb0a33310f48cc57fb831e5fead02c8152915416e82d89aead035a044da574dae9a26ba95cc3712571729e4809ca6b7bb6f744da511992aa44628f1c2e723c556f64b095bcad6b0b34b5a5c6985a271a2b4bd69713697166e2c89b4a87f1b34b9256539dfa594a7b4c0cd1ed1477e8ef89aeb17b54ec8cf81130c79620e40d9882a03f407c4d651a7a34e26d2bb5c4292ed5686e2f386c923f14e5e1009396b09b3bf4c265b4fb69e43c4d0d94b6a1e36a144d85aed910a57ac42e5ccb9f3e4362da7da1b166a3ff4da78c4334362cd47fe92cb259a732c3599a710e5e1a6c9265a8591124fba9bfd5eb3545671e3d1881d338d52fe3ce94beb4376b8c6669a1b39b24dfc4d693c91369686eaa5888913614dfee6c89b535c633349bf8c433352732c5e68fa8b997732cd0d537f9ffe1cc4da78ff316924dfcd4290e935da1aec31c90f1109e62f4a1f5aed8d3647da9bfdb4f1fe62d2487486bd0e624dfc35d863935d94dfe34d91f6b17b1584c5e5a859df63c0cd4254f3a6724392e6cdcd929e64dfc34d89af340a0324ae65a05a9e64dfcd718ccd39b21a7c34b88f1120a417c42987cd370d4dfe9bf94f335c63334d0289572c121f34d3a5a05b9b226bc06495cca6ff53cc8ef94f326fe6b8c6669cd929e6681448287a711f65c4cb6689ad05ba24143d388fb2e263e3c0c9872f0d7e1c9c15e87450e9a454cb80829f096a421448889b0a10b42144d9973102be46f4b889c88a10b1afc82090851cca6e52842c9c110c242128a9d48327dd5b364d6819305ba08649bf96cd22a626c2d02dcd92d3e26b2a79dcd9135a6b8c6669a71099605fca79814d340a0934b4f96ab297a0c44215952aaf23417ce265cd9b5c63334e6c979132e65e44d718ccd0d367332cb9da7136461a8435194b71362417cc6b5cd38f4e43d2bc8cbcd1f52736459a8ffd369e732c4d69ae3199a26bc622979132be734ccb9817b2dc21e9c4828957364619dc34b933338b6214ae6ccbcd1f5226b4e6c86b90d7e4b544d78c452f22657cc9d9b4f1fe62d240bd96deb9b37364d719b2319995b7e35f9516b9b373644d681812dbe69c49bd9ae3199a1a843519581135a255c16582e903fe47ccc5991b3388202f44ab82cb008226b421191b30abe154cb9e92012cfa697c1bc9545136669ac26b991ab8837104dee9c03240169c65e68fa91ffe732c621979132be64ecd389cd2ab031e9cac0537bb9b226b40c096df0d461a845e68fa91ffe732cd718ccd16924dec7f9997339a64b64caf8c432792255cd8a56df979a3ea47ff9ccb188a5e44caf9cd332e63fcca8b8b48b9b326b4d718ccd39b21a7c34b91370d3626bc9bd80c905ba4a329bdc7a710da417c4295cd9b5c633343d39ae31d3e3332aefd2d72bbd686ebc8993b32bd57364d682dd03264a328b6d95f2f21577eaef9790b99b24143d388f4b277304ca7f5ae3b5c62ee4a9192cd32766b8c5dc9523259a733496d916d13626b8ce668ffb25b657346228c43343626b4e6c81ff26f5686e4d89ae3399a3fec96d95cd1886686c4da516d980a30447ff9444b2774b5496d94ff1772548c9668fff1825686e5dc9523259a26b47ff9a1b39a62d247f9993aab9b310c62295cd22da5b7ce6c89b50f620b045dc9523259a01044d68fff3166734cc9d993720e610b41ba80890a3e03f408d9c82b9b32ee4a9192cd1ffe734cc9d9b8539b15b7e5dc9523259a2d247f996df3276734a8b6c2a505360a7c3598bb92a464b342b289b512ae71048b69a5f2402150c4d98379399e10e44d6809f02be6ff4c8e5ccf96923fccb6f993b39a57336d718bb92a464b347ff9ccab5c76b8c5e68fa8b5c726c49679ae313623014e669ccf25aa3fec96d8c4525d2304ce6a9cd739a173564da9cd523756b8e60892d71ff64b6c6228c43288a6b8c97491bf136a4df4e6d515d8f6a45728dfd1bf39b64ba434d874935761b1c3648f4122ba58c44d68f7d057a5dc4d0797552a1946fe5a48ff3369d5dc601b819106725dc2e6dcb351ffa6d3ad71cc4525d26b8c62292e918861ec4e6d9b4f1fe63ff48398b49166a18548df5ae3936a6d3c7fe8b3511126b8c34a8699230a417c9d5860d10ad7356e6a89aca9973fcc9655c0386f2150c21c98ab017e027c1749c02b9af6d3c7f986bf1ffa2cd44d68b4905be02f439781ff057a5ef44449cd72996183433b895730a64094da85cdb8d366d3ce6ccffd34162cd2e6bc81506f210ac044809f261a614cd4e911d04ee6cf2e6ac193057a158c9d4888927dd734e6099cd2b99f3014e678ffb26fe3112e69cc0f238d) (ReplayFast.packedGroup 6 0x3b6c1ec84cb2d6a746a929c08b13663e6c9a68263311e60dc075925d214e494c7b693d8aae30e74398817f099654ec8cf9571208e54a42568f9323ca4122a94c39d2a52423a928d3d924a17446d3d85633a216e06c119b80ba2f06048695b7dac323fa447c889f2b19745610297c8aae321b404586250c41742ee858f170d4255c4a9d9d0b1e2e1c6ce8a869b03021cc4986851f377a4ce4ab49c63376955c64da9599a0be609ae31c249049a583addad19f03024c3428f9bbd2672434c4d990472e261a6cdda9bd538c63de4acc84d32c1626c2e31c6a10302467c7b89c632da21d24cde5599a6d649ec8248039029e3dbae8add0b0e3606048cf953b099674544d995992ae228cc986851f2d6a6ef499c904709b61354a94831136fa3ec41d680813a2d6df60c09b7d0d566e1c8495b67a61a6ef499c818136ce746412483acaa53132ca9493513a2f09341249d17222956660c089b5304e255cacc9bdd22d247949869ce9228a08bcb6d5571aa76467ce8584cb03021cc4986851f377a4ce4a74904709b61354ab8830d2d6a746c1d6808b01120204116824d0492494cafd81c9372200e4bfd8f6eaae34c3428f9bbd2672132c39896b72a524d44a93808b045a093412492532bf60724db39b912ae200e436e902d2cf6255c1dd90c4ba371c6c0c08fb121d26df2b5ac5492d69746699c81810d4e6d9cdbe82cd1f61745e01c81c8ba2b06048cf9054ba1754ec8cf9a7b02f6742c4d990d33a0e5adc1879339341653e2e89ca333a2305ec8cf92c10c664fbae85dd0b390e26c2888d19f20f619dc48197130d6244448235d0ba33e742ce889d0b34f605ec2659d0cba2326d4d3d895722d26f742a19d0fb9d207fce3e4f0d9e123c3478893e2ba1b4dac98698b30a3e5b6ae85da8d1361742623f8481377d741e4d6817b268a434a791c7bb1e4623cab76cfe90e2e5bb2cacd959136945162a1910f22897416436905f2d65736e48b9cdaba071e6cb4d5d01903e499ae7fd807097223cac28c4a509a6458ae6ddcdb1365708e80097f5199a4c3ce118fc0af9b5f34c285cfd902a252acbdcc1921ba65eae7dcc2139f34374bd55cf7980a64da8a1d17b2c653fde9888d551a9e42fc7f18ff6aa4f0224a9358f393663dbc99e923d03aa4182da3c917368d712e20f842d30515f2e72e8e5734d223e42698041061e10acc73835306c20d8c7708ed3091e1374be59b04b83b3a5ce0e4e618d4223d293ed9d9135969d666a9a74abff1cc4aff5a81878e28a41e657259ee23fa4b925209922a25f49045103a26a255c93b5cd7935e1594e6b51cf8136473a933c86d297d72de6668c191772512c9589cb71fda73d666b9190b9e33e6ca695065a33e1d248325079a0f273c41be89ad2af63df477f8f05040e73d484387b720be421c20d9267362e26c2933c2070a6a147c8479c091efa1b2c93384071362440cc4093d5135a445498691b7350651c41dc9a80b9eb50544d7966b08ba423a83cd0791efa26b44d88f051dfe417c9ea935d39e21e0cb48841b2af61eb4e7a853506fa147c10292b534d64d44b5b911507ae0f4c93e820506fa106c19b8f051dfe417cabd82cf21d64db4cde9267080e51c293ed27d1cc227f49ad985709aa130c9b59c4a9cc3106cb5b83371cc21054a3883b9353a46e2730c4071cc63984b6798f326ee450a83ccf7d135a26c4e78957b20f222249f799daa0f326bc0c9907908ba423ae7ad351350573c6e7889b0b9e7090cdda5cf19e0a3bfc82f87ad11122142e77c81531016c2620d9b08b9db3494693930f1a3a219466657a786ee5e9aa42c42d0836216275acebb1d695b7648a96dcb96772cc4d5573ba26a5cea9b8d3711369478e29d91e2aecb1364bb2569b8eca5a6ac61d8c3290973ae0cc89acac6326acaf79630b9d305fc265936ab9cf36f446f8dbea277132c89d58e99a6263a27decfbd136173964da882529b9738ee6f985ab32b1cb4cca5ba984ee6ea2e70d85f39bf33846755cdd935e0b74060928cb6a36724a27502583120aec15a5ab7813a0ddcd5b5a0f9f3a4bc2bb8c535070e0f2ab18d32f1edd6aee4d68193296a39bcb8e5cdbae2626b4174815f00966efa8dfc731315d6af63699abcb9a326ac20f9106b13726bca81989b2145617604f93e9141e53527fecffd30ba2f349615cd7935e034c1719064a43339f4738836726b64862cc6c2cf2aca134ccc65bbfb77e26b2b7dd6fb2dfa4892e6ac9ad1f7643941758ec92671647691880fd0c9e435a89fd13512ae44fadfec5430a664992e67d0490759642e4bb990ab26f66dc86e97aab8072d24e0151aba0ee46aae01d4d725795516a259952b883512cc8c4e6782f65b82933c535211e147c20a92670f0626c2933d26706221d9c8db935120160f4c1eb91151cc6399c730835b06aa127c26184c7135a43949ad910f2c0d668699c99a126720f741f096eea44f0c3c7649226b5374d34d4d51b3a69a4e42dabc08b36ad47ce1ba92d4b8530dd4298993938514dee4da853121895b7eda594feb27726d42b190b2a5ab14cc1029c28a6674b0cc8c59739f3e47b2b55d0ad11065e8adcad3772362411c0aa804b20915c46441882110a14216856843923cd3e3e60c90dd2bbf3084d3c56039366057c83057e7999a685cc2f94e719d63bb4bf38cd53246580a7f9cff330ba))) (q (ReplayFast.packedGroup 6 0x72340bd841b070e12acbdd90e4a16b3f6c39886bf0e4e3c5c85a86bf2222255cd8a50b58d7e3f6c39890b522de454c35f8731216a1594393819526da4b028b7c7311fb645bc4da86bf0e4e3c5c4da911120be609a8b7d16f39d65ad4abd9d14b9d75ad4e7586bf3a2973ae4d885af0e623f6ce758219249d73aee7597c92d6a47b44d89d151e2e1cc47ed97d106ea14d489f905f216a703449d8f331e6a6624a699d130bb210b4d159d0eafa31a5482f9d14b9d75ad48f689b10d36132ce7583751fb61cc485a8fd5085a7432be4d1ed11de5ad28f6d1ed2d6a1afc10397c8a3db3f6cd2955ff85ba3c2c15a521b8d7e486ab5acfdb22225ad44d989b1122e57fcd3291ecabff3f6c4d989b1179a0dd46e68d5b199a36ac3988d1d2bfe34c48638ce12fa2310ccf8924f3782306410386bf0d3614d46fc8bb91ffe69c4a2595232dbe657ca8f97cf21824b8c6cd91012c9a4bc4a568dc51b6a5704b398d531a7a685ce708cf719f25d3c66a87ff06de526ca7d842d2f563084c919a19359e71f2b5ac9b50d7e694c78b905f304d5f464d989b1351a05ecbcc96c7305157fe48b956aa2df3f6c888916f10d2189c31795ff250e3c4cbe84f8fb2463e3ae64c2dd26da6f0435e8f17399166ce35e9c72a2231aec3509a52b42b26d422885613429638e9ee929b22293f6ee859afd0d7e081cbe45afdba166bf40af919f0e2e1af435d953b1fb626c2d7ec9b33a161c5ce4689b09fb73d048cb9bbeb93b3dbccec8159393a41d2752c6a11d49611e3988917375e49143f987c70f921f0479f88d926ea1764c2352fb8f3e3a7a8b0d1611ee941eeca299f2b30b3cfc89a9be6a34321b43d39aecb6eb1e9cdba524b866e3c8aa7bc33326b1411e1878ec9076155aeb129ba7103a698acb8ccf932e16e1e0509a9aa5c3255c9705ad18a5a10ecd6857b799aa5992d8cc81d1fd173eec919cfaa9ab648ccdb55df981a577a744c63516914ab60c0817b24993a1e93d91578082455acb8cce132e13f660c0817f3831522e40a948aaccb5b34e705099988673e2dbbce8501b96b064da94f135814e6e0f2939ab6c721bc43193d92156241c4594fc3a15a10e44285337866e106c99b5267abd6499a8f4c9172c25742ee8588690c4a18cc31691e91f864144db187b113616d8e434885510ba4f244099b62ba17742c1ba8379304d526e3ea87db10a9742e4d89d0b085a106c3d89072ba273f54e8987df2935744e42a88530fc6526a936c9b50a6211449364f198cea5bc2bddc5350ac25eece0494912ed95a360c0968cba17742c78c8f133a266ddcb8990990a3e59949a281e503d20ec418796daa13326d4c139099216220a44158fd934c63a1c2d45b77acca280ce858f132a766a84dbb89b5304e20a4415905f1fd24ab2dbbd53b2cca280cd50851f2cca4d14e858f19233e1cc41d683b106220c3c99c8f8136ee3a243a494d50a6a26cc9e89375315e3cfcd8c88e52f6d744ee8989b50a3e5994dc3830f03d20794b6d5b87acca4d14b5b5d13ba163c4cb32934512ae3c64a9d9d1313666e1cab597131362411c188830f2cce4ce47c093751eea71b4a7b88b5311a19cc92587d323421a22823d3452d6d55aee859665268a3c4c50189572a76744c4d9956b1e326a84b5b830f26723e049ba9c6d0ce6417cac58543012e6c628d0d1a11fb16e1e35796b706226e1ae89ca03233e4152b32dd0b1e320114789919f2a765994e8990d3208e26ccb89998520f63f642d492fb1fb6582c269927aba27601cb46c17b34f55996e8580451e26467ca9d817f099653a47cd9665136a609c82f968d24f559960bf84cb3a160114b3286a924f55996b329a7b3a266bf2b32d19f2a7605fc86989b329d23e6c2659d0b008a3c4c83c96650d5249eab32c4cb02fe255c398966520be3dc4ac585d127fa150c93d98af0cee638ae85dd0b222226d4c13882910563fa2e85dd0b33660944b5a59b3b4f605ec88889b5233e54ec869904720ea26ccb898f9b12ae66ccc1392ad37ba697c4159ac30a86743ae85d111136a742c4ab9d1103d2079450193452d6a5e2cdd29bb51e2e5662ddac285233e69ecdda8285136a467ca9d8f3d233e54ec82a4f3d936645a4e45809704d650d414e988eb76b40ec370809729aa26c4e4689b2ba2344444da89573a224804414882b1fd1744688889b5233e54ecd3d817b12ae480483a8f9b136259942d8905eab331a84acc5111a222147cb5a51118a3e467ca9d9111030241d47cd90472e26434c4d99d110d36742c3989bb51e7a54ec8cf90d3136645d4269960b136145d68ba9049007e49ea79ec3b106220c3c79e808b13661cc47c09bbb1d1240bc78d93750a6a5edcd8c4f3d9e7a134c4ec83491e7e6d9c0458f7f242e4dd40778f2eb6cf47947b94f3da2ea4dac7b95bb5aa76467c88881813a223c5cdda9074a2eb467ca9d91e4a2237444cd9d19f2a7669ec0bd90751f36411ccd997130e6223ccb3291112d06650c2e88625205d7446e88851f2d6955c60639470ad6b4d1439883ad28a6022c312902eba237444b5a873102fe132ca9d919f136253a428f9d0b2ae20ec4187831122ea411c26a84db2e26434c79e9b670e92746c29a957b24a6469ae8dc4cb02fe467c29a9253227e22b412499bd0d56608ab5ac51f3a2205fc8cf953b208e135426d83a9075a) (q (ReplayFast.packedGroup 6 0x4fd4d99953d2e222074d3197c31fd24d24753535393621ec452085b1136626aca9d853302be4cc4a449bbf233e42d4de090e50d4257ac428837d27c24f5c47c891b26a64252d99d8470f6254ec85993f513562904998815f0a66134cd1c88fd11fe01042d8837d2e766ccc1be815f09a626ac020842b08ae1164e0493cf26ae729c76c90191ede0c441678f792836715c99c86bb255a55a2d99d0bb349e145440f894b268e145c8378f893666207c1be973b129625c4020919f26da4d4c7e25b339d4e6efccc184dd09ae0604d994fc5a16a55929fac4d927f24f84b5c50b3a16660aa9a9c37d2e76467c85a82eb00821afc4a5936d268e259c399935313823e24bb6945f08b24f3cb6053e188a244ea9c1c37d279e693a859d71d23be4fe2c23d847216626ccc7689b0a2c345846105847935642cc4d9984713621e7429a8375227e16c452093313a2a1afcd949987268e71bc9c19184a6634fbc99851878142435ac23c9b106fa42cc4d998470956461c2d7853527c24fd2c23d0b3136626c44d59c01030254ecc238901083e0df42d790e50a6a07a47e293e108b61174c7153e1a7c242eccfb931cb4d35f0c7f48f7126926ee2859d0b334d21e9c480853311ea26c4dc29090b4d31144847569bb70a4d7a859c15f216626ac4d8969b08a2115c22c93cf34d23a9c8cf85b127da1a8497d53ed936226acd1086bf25f641dc9f6569b93621e7c299837d2e76057c4809a4f21765a6ca4485af0b62557478086731cc24c7497f96f0aabb3dc4aae90772d164884a4bd49727094fb6a018fe91ef24fb49a091aca16714c41c3913f216624044d59a210d7e6c143b78815321250ece7e99c5305a22fc7b08f5934426c143b799090d7e14c41c3913f39fa22fc480982d102a42cc4b98f4b0a6270fa7a5ce9f11f23c5c7a5999135ed3d669e492ff1d3e23e478b8f591ed63d2c95796cb35ee2624a13969926024d1c93791670b5e3d44b3b52ff82be42cc48094892a7611444d8817f2c0216bc8728fdf83d260d27a5cf591e961f949378fdf25fe2482d82da2121662404a4483870a6226aca9d841f360a6884859890129121afc29883872a76147c28a930b1d3e39840c094110e923c5c8599b1b13564f3c20f838720be4d04dc9808b27563fa49c087e513616c160af9b0502be42cc4809489070e14c4a9d930b02fe3af428d851721ca3eec0f5934505d64dbcccd8433062e62c41e55b059d3e0604ddf941121ca0bac0f489b131da6c140f4838709ea5db4a3084331d364e42d82dbbb26726aacd82513b82fe44eac23c34126ad5f1e4d580410e921acc9e7845936264d0480996c0a35b3dbc01a91acad83668c99e4ea7aa765c4cddf51119fb616c48885ac9b39e6b22888d1111f3e619a821d5eb2c497326c209030b2d30b6ccb45719ae3273241ba92090a623f6c82182070d7e693c8ff9a1f0a36145c23c847b2a7642d4ddf90a11d7a0bac0f5999aa1671e7c4d850438e623f6c9279a53032a4824a9d89b120864db4e0990b2a0871ec47ed9a531e2e1cc49279111241254ec9079b6920be410cac5815f23a24db4b8e8a4112ca4f5ca3c8ea6af77417c42957199fb673241ba92090a621cc4a9d815f23a25c6435f9c552f76687c23384790a36145c85a9411377e439417581e926ee5bbc1e797831dca5b02b8cc7311fb6474488892092a76694c927936d1e2e0654e099c2d1362417ca9e5cc9b9920df490485332e321afc84a571986fa3f6c39891d1249e0b74904815f0a663f6ca9d911134a63c5c0ca9bbf2bd6704cd0f97192f8e1452e64c375243648240af8fdb0e6254ec8e891113992687cddf54a7a3d27054b3e516f84fe4842904d209136a1afc3988fdb0e4e3c5c35089b520be609a904c9b1241245bc35e85b113665f0c3c186bb294e29044369846a41348248538fdb0ac21cc4927936d0432454c8125209a2de26c44369828a14f45bc4d898ed13655eee8e890c2b3e36184692554597aa551298ed8ed380241e47f450b582f60604de04fcf843257fae7dcc1939f549964d98787122e499479b8fcea2c3512cc914f8fa9965b7ca258f8ea80350048b051d1840e47428b7cfdb22de42d498e99f1136a15941be93c0a63b4c7434d818113621ec44d9891734e63ffc85a89b506ea3f6c8888bcd1e2e45bc6d587312a76106cbdd95b90ac2104c202840f0a96155c2b28dcd28ca310c92791010d7a5f0cbcc8f7d0f064d7485389b30ac25e6447f935d0f061ec49eb840f0836245cd398375110657ac9049b7d10ba4f54932886331e2634c1aa896b008a27047c3940d06d20db4b82851720166e6432f94a0a14f14d48638ce11b36429c4268849375e49148a491cb32fa0c3cdb884ed37ea0e6c7b79771267e025c9925b71999a2ee4a919b4b29fe657cbe78d31259e4b5c96d951f1a3a430497189b50a6a512c60c8df936e23a5499c8f8336222d24d0c99232fce308469e97ab1aa6335497692f1295a37146da95c11fc672a47f09ceb31f165f629a841b31e2634c1b2836906da65f428b9bf526b67272853c53513664d743c19a7325524f5444f98f11f26429c7cd918f06ca0da41b6914b05b24d6c7d88517371d73ae0a599aeaf7742d44da8375278165c63ee9970a63b26c485a89b522de26cc7ed87312a766f04c57856505ba4c7429a965d22a6) (ReplayFast.packedGroup 6 0x1a8435f9c4b369e59f44d984ff0302255cbb089ab2a7668047bc994b331968060c086a134023fa2b4cd6990c5a4d02cc8db4f0d461a84b3e84ff29e21afc4ab818113665d844d599911fd20b2cd00c767008239ac4d89a013046134cd8f5a018b5e3d04c1a9a012d95712ee259a69390e26c2884c6bf221169a6dc289b0b8971afc4d99c4b105220ac7f4934902be3a9cce989b0b89754f44d85ca992065caabced17b2f393a260bd818123e96a5e617827b18593c4672e8e5b2f593c1e7838f091f793c3e7878f111f79517e7298e552f596d3eb9d817f2e7626ac9fc9b4f02f205f40c089b50d7e517ce5d89ab0082108c42788f52ece40441869ca6b69f4fe4e4a89b528be5cec35f8df7166a4b2c4d58d5b303220a44158fe936463334da79b13179a30645ea9a972dbe2f348638d1d1a623734a25817b216a310c8ef8e890c4a657c5dc8b5d2a3e6d7c95890c119aa5edc8c892e31a7a61846a99ca92c65517e9fc9826af831afcc1d833706225f02e50da1734ae5edab9dd29b136216bc9fc973b27f226d4c13882b105254ec35f815f394241547f4935eae7726ac4da8957304e213c414882b136626c4e0589b134fa6a3448b973aa5374fe44da89ab2a7626c494d89b3304e20a441585af0b622904a2f89b112ae6a3448b87b1370a712cc499a6909660104d37545f922e425a94dd3f9136226d435f953b02be728482a9b8526bd72864da86bf304e20a44159a631fd24d7ce505c95936a1afce4a5847936a25dcdee573f8422403cb9f58e9b1d258f2bf7cd1d218e5fba9fcc20527f1597e43595bcaf8305fc02089b1122e69bc47888eb39765f044565287aa7e16bc48b87b134e64d74c769a63250e634aa31cdbd1b7e58dca6188df28c565560f490d2a1f36eec87c522da45a26aacc6c9ab2ece4d5caa08f6eb93b5eb4987561f8faa1f7447953f9a7f216bc4d84f4982fe132c0208815085671e4e1b83550622599c7a45287862201044b18817250e4a9c3169375268239aabe5d3f5237626aca9d9c0926ae057c1c384230f6214c402097cb03023fa4b0f8f7d0ece3efc3f288f909a63b64e4e919f26da4d04cc69553366e1044203995506ad5866b0c965ea7f326c49fc953f0f6226acc23842b12c60104e04929b122e6a34d37529b935654ec9ab804106fa10ac9fc89b302be4fd494d945f38aa0e94be59ca7030248a294dd33d279e4a6a9fcd3f90b5e26c2ce0d9c1136169be4d89a731fb20d541ab8ed9062269ba9fcd3f926a626acc238041085654ec1ba8535227e26c448b85b114821ec49989a732d366a3499889170f6269cc1ba8535227e0104215817f1cca05fc29a842b0d6663943a49b69268242ecc968f8129e5399673286bf20f25cecdc290f5249a4d24d34956523ca12ccd994e6586ea4f02b4dd799391a4f5cb0988ff2d361afc7329b8520be4d1ce04916b10ba0d541ab88031ea60c44b339b7f33ee4dd47ba877d24bd5a6e1ba93c0b667073c9ce91d8ae7705fcd39804130760cdcadd8311379e69beb3398d51e933dd47c0933924f553ce0bf84b7095670dca79592da6ea0dd402084cb2b3a554c0e09823029a41240f69453325a44d47ba88b3115e3d244739a6ea7f34d4c4d59847085654ec9fc85332e76057c9a993f9135654ec442921b266270b42389bbf233e6f0478b86a12bd626c4bcc87b136665492b9dc3752e7626c4bcc9c8d351a1ec40c0969b38126e14e1690c3343e119c23c9c1321424d8c17581e9268a5db4bc097eb2f060e8c772999ead37134c4d889170082729c76c835706226354b338f751f024ce493d53f9aa761364228817f27c20dd44d893f938aa5a6c82a5353a6a616bc4d850e1a1c2745c47950e189b205fc0f150b386fa26ac2159a99011272944d593dd35b95f2e9a48ea711e548a64d9815f0a6626aca9d88f929123a9caf89229233e0bac99c934136b25db29fac4d927c14d4e4d88a410b6233846cd89b31356611c666953b26a634c42988375218e4fd426993312f9626ac4d989b10f6242cc26983750a6201042159c0926ae4384e538ed92f8e0c34e4e919f1d3671549c1929b26793a6e1ba85311356010421590b526826cdc9e19011080e3a6c724815d23655f2ebe5845102fe23b482a9a4f26bd5f2e6e697cb0d7e4252be5cd1d13566d3c59a92cb13661ec48598fff36962f345dc92c32896648c8e38c4332be547c86092e31ab659340af8dad2f96356c62189b302be26ac3d890b334723ffc59a8bcd17724b0ca25992325966d2c0208dad1a3a401c8e6874936266604b62934131ce6e14ab298231bf247fc0f598eb21de145cb0e962326b670f2be5dcfb2f6e34f46a996732b825f2c6d689b3232e6e146fc9c2d34aa503abe5dbbf2f9606049a457cbb77e43949a481e9370a63acbe553f593660dd44d8953b0f6226aca44815f377e467c85a90e5268a147ca2957cb9bf2503ae1ec4dd377d72762989ad939395f1e4d59b1309a601043a486b3268207041ba955330464124a2989b30a6226c43d8842b2f8e70f4b8984dd13fe5db4be593f4b87b1d244d9853121763e444d586b326826c4c47e83752e761ec4e1e99812d8a59d435088e520be43644a5896923a63d5c7c48f552eda5ddc8cc99aca7eb6d6499c5c3d936626acc1282b52aaa70f29a9c9b313621ec42d8935302be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f5c7f380df334e398c08599a936ed5d9e0c0927aa027404cbb38731341661549b694f8a02726cc29e9c4b0d7e404c95681e903ca4ce4cc88f3aa55b1afc8098731255a61544d994b52e26660abb3c41b13560104e5d80852aaa48d4cb7934938bd404e4d9853d135672ec8098a0326720c3c97d916309a65d9a809c9ab3976010420d815f2026031c0619349333605e4b6594df32d5404e8099162b2d7729c8b1599b838246c4b899950a02726ac02090130836134c0e0817d02f25b2ca6f9ca69e7714f472b8e5d062e0f5479d9787a15a6fdaa51c6bf2d761cc49b6909706e226cc29e815f3896528c7298e59012e0f64cc89289215a5e1cceb54a38d7e5aec398936d0302425c4d989b12946134c26784d133361ec4a4454a3ad76060435186a1212e1afc4ab94a332d64ce41879957270d65aecb5803f00725aec4d986bf389626c484b86a10d4606044ab94a32e261cc49b6841b06e214f40af90d3302200e401f89b309ae255c35f96bb0e624db435186a1212e4d5401f904907ae0f4c01c89570d7e5aec398936d0d461a8484b8371136614f40af89b1061a0d141ce975f077268049a6929f04e253647b78eb3253266a29aad355362a0ee482489b30a7a53dc2839a9ca9ef0ee41da8371136614f40af94f728b64d3475d8270a6ab00fc82483d707a600e44d984d70d7e5aec398936d0d461a8484b83710a7a057c4d89c09362a4d54baf5811b02242b421c8f3b1ee659f44ab86bf0e624db435186a138960c34a689b14acfb59f421c83711366534418c845729ed59f6b3e96b6b2af53c4cab54d1a15a26cc29e815f13624d34a688fbf0782496491b9aeb0f5e6932a68d34d136614f40af8f4707921d2404e94d12fe263ca79dc9570e62106c1b886bf1f0a0c5ce288f4701421d34e518641226219d479d8fd326196046bf5928906320c5c2378469013a3dcc7b781453022097c90e575faebe1ec4444905f362a5954b82934d335209f4136596b93661afce2590970d421a8c0c096bb12ae528ccb5971308363d140f481e52672476418b830f0f766fdc1a990ad229e48fa7a2c18124f5528e398936d06e226cc29e815f393646c4a519339007271449c3809d267a59f2bc3c64f2a9e717accdc9b30a7a057c8d89bc52302079c99c8317244a666cdfb59cd80821afcb5d873126da060484b841b136614f40af89b13896255ca51971332d6673472b8e5d062e0c3cdfb87b106a642b4bc359cd80824ce493d54a388360dc44d991b1378a4d1499c8317061e72f491294a30ede5adab5dd09706e226cca5b96bb012e0f642039288ad7726ac4d894b7212e255c4d99c4b0d7e5aec26984cf09a267343d89488b39b02fc0c0841b06e226cc29e815f1ff267349e798271e8a079c99c8317244a666cbf54f45817e01048d8919f2682662cb078f451d423fa49ee8f2506324062ce6c041136614f40af92212be2726c99c919f05b20bac87293412c1e604cce6814d1ee63ca44598e6d1ce242b491d9aacb337125421b999aa03342b4bf556bba96e26ac0208181212e106c4d986bf2d7665ac80c8371062e0f5476c83ff2fd540664d5818100824ce493d56bb88360dc44d9853d02be5aec9a29339062e0c3cb4797eb07fe0d7ab5dd1b12aca5aea7d3c4331f4e489284bc9b30a7a057c4d886bf2a7e6e14c14953d2ef61ec4444935f105220ac84b92fb22c6465c48d84d3377e40644d9815f0d7e4d7cddf88ff12ae0de4884853d341669ecb468863296a53f49a29bd32b266faca1a99cf304256dc7bb8507380e0c449e25bd386f226cc29e815f39364884df59435339e237cc108e5f05226f4a80cc9ab20320104d42810b1cc64bbc9268e8501b203848c58fd71ca66f1473894a902f23b34ae45593a68a4ce418796b6b8230454bca501993560104e5d9b55203272f48099c11267249f48d854a9936614f40af9197295257c4cec9592b39b566c99c99cd11654f36b7793cca9533df482994a8a99b027c29e9a9b06324502e21c37938856b0643194fcaecf26ac020842b13664f0c3dd976706a6465c0ad968ea5df6e14cc05651870e0e2c7d75017a02e662ad3fccd719d6556ababd5c122f63f8ac31da5730c566461b884392f29712ee2589b133221afce8597570e62493c0ca953b14824fbca3286bf3322742ce0697570e62493c0ca953b2412057c7dd99ef3a0e434cd3f8371270e4ce4b289783063211bc9d05435a73a5e0c18c9434b8976644e049a7f8d7e742cbab9b8513616646cc8869b34fe26ace2586bf0e5e4bbc4d58089396566464d582cb33226b044d887b138316b064d89c4b03026b04da7999112ae1a8c35086bf362a0dc44d584f12b46134cbcc55a38082568ad60c9b10d421a8ccc89ac138966d3c2a5855713561afc4ad8387204653c40c08041084616bcc7694cd381207040f589ab31ce4f0cd9b809729c2100c1e554cd922e256c35f84d334e65334bfc9b1d1e816646cc8869b395166464d5953b0d7e6644e5d972b09a6010499d89b135c25c4cce95ae19366057c35f935f35c15b2e4d58423061a4042b4ccf0f1e2265027efc9b302be43947ef9060b3236644e2586a30d42417c4d986bf21664a2ad00c6a30d426c52cc8c6a30d421afc4d99b4f389626acb3e94f10a0666444d89a012d323fa47a096cb0fca3f94be55a018d46) (ReplayFast.packedGroup 6 0x3f8cae0949f217e4c44987820527264314bd6847126c552b66d5920925e24964a569a4b1b8a63e46da8fe12ead4d8e9b1939ea99b730c9435379936244449bc9286a22344448638d1d1b5a26cc94391431b362ee4a91944b1886338484b8df9136a37346989cc329ae2f347ff9a7118325b7ca668f4d32be2d24b529c4b218234f49718d5325da3fdc9439cc3212e26d48a191112d8a658a7fbcb3331f24ac47fb9a7f199a45ec7f195c1271a4fdc6da94c3252d3fde6cd90c71a623474e258d3d1aa64bb46d68ff719aa6332b62c41b070e4cbce5295270a3e6764b625963b812010420d89b302be425c4da83870a6a0814ba5932f05967294cb19393212a147c04499d92786155cadb84cf1f6163366cd8ce1136234c4bfa8fe1185a30bcc66917b0e1e3f8ccfa9c74a223444494385dd1366057c3989097136a14d44d89cc31d0e619c40b9a651f3e3c547bb91bf3782467cd6c91bd267a72fc82990daa2234a1c84b89b51362450ce6189b302be14d4a6691109e9b512c5dc8f4ca99b6104a665287a50e26c4d96909722863c8c4d58041084626d41c38535040a147caf79a6b05967294862980d37764ce475081c69e4726ac0208423122e06040be817911e6458c79187af0f6a729cbe19cbb2d954a1e4d59b2d2286258c4d898ed0082108c48b87b138122224cc19a652d265e649ae9a73394e5f0c7f4835706224a1c95398d52cce677c81e5b2da286425c4d989ab136a57b4af7932f26793fde6cd8d311a3a712c69e8d5325da36b46709a7f22f634947f18d392b823fdc6da9b2d261d3fdee258d3d1fed450e6cd8bb92a46512c6218ce11362425c6fc89b51b9a34c46ad87b1179a69c47ff953f2a7a6d2c68e8379218e450c48b98ed11e633340c09a733282730c60c94ff32be547c86092e32c9a58f4ca09cc31362450c48b87b134e623cc0c0953d06f2425c4da82e939de40dab1ecb49343273ece258cd51a7a354cb3995c1293e58f48bd8fe131f25a6628f980cb28326c48a189170f6263b4d3988f303023334a9f90c7305210b4a9e83791a3a2ee4a918fff369669c45e68d5b1b36512c621909719c237e46e68d3113562cd49619923238e657ca8f90c125c65934d7d8b493282712c66a8d3d19d6354cb3995c1293e58f48bd99451fc25a64a258bb9200a3064c70980ca28726c4a9f90c71a3a2ee4a918fff369669c45e687b11ab6366ca258c43212e37e44da8dcd1a6226cc8a1908b39863334a7f995f2a3e43049718f4d2c65450ed7d8b4918862ee4a9189b11ffe6d2ca258bcd166a4b0cc9191c732be26ac6d6953f218e60a4216953d06f23474d388d5b1b36425c4da8ce11bf2373469899412d4a712c8608d3d25c6354cb269633228659cc6669a7f2b8236d497b94ad1b8a36f46df944d11c2688c9588c190a3e549cd8996c49e9b73ec1029a1927d22d22b62c34f301965065dc8bcd25863ffca258c4339f66d7c3599b1305964c34ca094232d8a61cc36c86db1e99450e6988d5b2a7e450acbbc53505d24504cbb94cc9d0f1aec3509a7aa06f4daccde5cef813e14d41ea9c4524126c0286ddcc30e621ec4b08881710263fa4c579bc13792467c7bb90271edd444639887b111124444b08881710263fa4c579bc93866180c7d154a78a3e568a8e7c0cd239d65de0269d08b9fb0b04ac85d0d935605ec3d8891734e610ac1ba953f3a19603616595a2b14736f46df9637289a67d4a6188e111be51e41ec85af31466034944548b8096434ae25cce1136268fce505633ac9a3384be78d1d1b5a26c46989ca119aa34f46758d532c6659cc8bd95c1328a36d4d96d45f1e0e4bdcc759b2caacb134c9e15011a9fa243c47c50979362425cdd186bf20225a344d887b11362425c4ab86bf20465594808891738967064d399b852916710c7ae9cfd1362245cd3981e9007e49eae7edcfd1f060794cbb9259111226c2e7ed0493602025cd358f72a9177034bbc88ff122e69cc9eb89570e621afca4585dd39fa529c86d9cef206e3a1ce05887303da456c85580a1332a1d1410c92690e0e09aacbbc7310efa1e0c8989c0b0ba23a1ad80db01136155964d887b11362425c48b9c4b0d7e255c8119c432aca712c84b901132ee26c492089b1330e1afc4ab9c432ef2010481184d3382a245cb099c190e6273f4a5394f124f625949e49cef268a4d1c92794fd2dda2204050983724b14906bbc804109a6107cd35933924f540464d8909720220604e43501193621ec480853e7936225bc4b293e711764902808c6bf212e255ce2190231362245ce259565135665dc84b89b1122e63b4e0a96132ef2255ce2586bf20226c52ab2c09707b26c02808c6bf12ae408ce2189b1122e69cc2158041279240440a981e5335e5594759814526da43ace04826d34de5724e53850328520c34d535011b4e610ac020901103d24ce4187835306ca3b4cbc3903ca02369cc020927ab2ef26c484b9b8538316c06c1b9b00a03740f480d90ad32ed3a864d5841f03723a848085097936246ec4d9853d02be26c435f90972026425c1b889b329465aec04b83d9080e4a22b5dd6bb212e26cc29e89b1389667340f481e52672664479d59cd8d7e5aec398936d030226cc0af89b12362673426987b129116736ce694a303021afcb5d873126da26cc8698e63021614f40af9767007e)) (q (ReplayFast.packedGroup 6 0x26c4d949691111266ace375143b04e20ac41489b10f3a2224e3799ab24161e748a186bf268e597c4ab9b85094a4934c68891b122227047b096f10ce66cd4d9c59ab9362255c0bf853d09b256c4cd5919f05d24f2ca9d85af0b623f7cd188f70a79726c49ca87f30f861efc9e58f20b35714f4ad889b102be1364c1a9c9b272a3e043e187bf335547be9e686bf3a1a5164d3797c138126cbc29e84d923de6154dae89b0b0ab0dc420f985523de1e9c48093cd3a1a1afcd3797c112ae05fc0af853d09b21144ad995b11f7e26c4b9d888920d2490c47787f926be525c7c09c9ab0ab609c41588291fd26154e5d935f265643e422a9630a1f305fca5981eb09b246040af9bc50a7a51bce4d90f9099206ccdac8eeea3df74340bf97c134de14f426c93cd0d7e55ec2ad854f080a102c25a9827105620a47f4935f2e8a46048f794b2af834f348ef97c0b13b0c44ca757c1af826274a2c93cd3a1a69bccf089b1111210acb9d8041099660140bf815f09b21afcdc287b125de72ec9a4903d273a608cd169c8906ca0d4ac4ed3cd2f821afc9a399e112ae69bcb2f89b12e762224e37879d313a4f7c81e59e1a79a69bca2c9d0d2af6609cdee88bf33c269bc9e69d0d2af66f744619827105620a484d59e1808210ac414882b12ae1afc25d8fe927a60c44cf08e6aae7774340bf9a6f279a5cece069834af83516420f9d0d279a255cbe093cd06e260c4a2c87a71362700435089170d7e4ae44ab9d0d02fe69bc0af853d09b24d1c83882cf0e621ccc3889b4f313a5f14b788765029a5f347bc96971362245c26484c51ff26c040509614ad2f06fce0480352cfe1302be0c4cb00820cdcbe095c8a0e30dc4e86817f279a69bc0af853d09b21afc9b69835230252ccde290493602025c99c831737ee42b483488c525aa6f72adec6a30d426c52c18dd0d02fe4f344ab9a6f0d7e5164abd9bdd117e60c4d379d0d279a55ecdee88c3118a22fc4b7896512ae1afc9a389b10f3e463c9ef95bd20e160c6c1d831121e660c4b4b589d918222e4c4e9068ad2f23b4e5d9590b4df4f348ef9a6eb4934824da75a6fb4de26c4d2488892d2e4f344ab86bf1366518ce21902328b210ac0209d0d099605fc3d89b85122e6154e5d9b4f2b46608caa9903d2036025cd1699c2b4df69249e69d0d2d2e1afc9a389571366516421580410d7e55ec81d89b1111212ec3d89b85122e6f3cabf924d397669bc18893e6b4935164e86969713664f344ab8041066e6f3c21597c1936222243d897c137366922b4bc9b113664f3435f88890f3a4d1cb4b93cd0d7e4d1c4d889b33a1a55ec8205697ad2e26cc4d888890f3a6d34b2f93cd330e74340bf93e320815a5ee3790b70f8a6d3c81e53e78e6616bc9f38e6aa8c726c49e686bf12ae26cca31945900827434265817f2d2e2054444957b227671e4215891706ae62e47a49b9b0f6240f2a31d463279941063ce8889330e597c4ab86bf304e6f748209071207a16c482f86732de2234c45b88bb21ed4f8e9e6895728b27434abd913b257240f43fa87f30fee41c48a893ad27c642ac7989260a94f10b420f9c6ea8c76d744d84fc7ac6e739c7e39462a91b523447d4ee389b24f847715847aaf6611a9e6dd0d3a2a26d2777c17f2b623bbc9e65835aa7641528c9c7fb0ff2464cc1a513bae325ceacd4c6b30e924d0294dd71925356176174985cad9f14ecb67545993565164cd486bf227669ec4ab8e870d466c5289ddd0d1366136435f9a7b08a244ecdc289b0a8b326d4e8a9d0cb35326accd489b50d7e69ecc13882b10523fa280dd01b36020e5c1cd945920913ace7b893a7288566a6cd49a8d136166a64d599a91d661afce069a7b3a1a55ecb8c90790d7e14d41ba84cb02fe26c4a5389171fd263fc0509b0107aa40da759dd153a1966a6cd489aaa94f1edc3dc94a6a5573dbc88a81452555529e47897c334f5450e43e886110a941166989044a12f6514bcb5045a08a737c69e52879a62431c9715cdfb9be67ca9cdc17927357436e8691bb13617436e869287212e26d48a189b1294e482475989b106ea05ec48b821905ba14d414a87b133062224d39871b24b24eccdc098369d67425c4da91430a6a68baa53c37502f6245c4d593c9058254fc3d89a73294d6e069a298233702583c8248eb304e1743684b89b122864a1ce8689b506ea057c0bd891705ba1ec4cc188890e367144a9d97193a0e704c8709d091f761564bc197eb24ee4ce4235976d1dca4272e28d3b338a174364d89143212e26d44d593c93a1a4a1e4d891bb1362450c84b89b5250e15944d9953f305210b4a9e83790f620a940af82dd2222025cc59930d2d8e3dcca449bc4a22326c48a19097136a4a1c2b289b32a7a0de4e28c15f04320b7429a827138a2442c11e9b52a50f450ccd399daa287450c8dd89b0a287366c5dc95232896310c4d88d3122864a1c88898ed199a4de468e90c7299a2f347ff9a712dbe657ca8f90c125c652b484b89b522860e1c4d8911126f2245c3d89a7333060604b4c54ad96664b0ce7d8cd5389634f46a992ed179a535c60c89b131da33348808917212e26d41c38d9b289614d46708df91b9a34c43d88889295a26c448b9983030222245998bcd1832431c68e98ed199a366ca259097136a14d46708df91b9a34c40af9977169263e49588fe122f6) (q (ReplayFast.packedGroup 6 0x6bfc3d889b0b5ff63649fc91ef31224a6c20f90b3392a4f244d8984d31da245c3c39aff11f2463cd3980412e3223fc79191e935da57ac2078f552b420d5c18893d5278e5474be19346a16723f448788f8b1b347bce4a929b27926364e4490b2b1b326c43d8929b23de4fe4e4a89b33532702485989b1314263647f488f3084672ec9e793dd32d65cb2e5dd1ef392a081485989b13142636494d93c939763fa44d9815f0a666b7411f826d233e6f02cb5cec532d5684673d9c0906ad72ee8f793f9314263647f4929b0d6665bce5d91bb22c6134c020933b049a6842e61d0c125c942ce9fc91ef392a4a6c9e490b31d0e730c4d9815f0a6626c44419057040e727c9e7845708b27024cfd9c7101426a1c7db933d1eee4d5cd249a12b93f415c35f929b2bda26cad24c609317971c63d891ef110671c42d89afd3492684ae38c2070c7670cc38b86030c1271c4d765a498c1218fa82bc9b123de725494d93c921663a1c1be841f34f671cc3519c570622549a859d1ef392a4a6c85989b2aedb5db482b5801814260029fcd29b27f247bc2b09c949e331fe478c53f9a53647bc9fc89b334926d1c4d85aa3b68e26c29fcd1ef27ea7252b8cd71927f14a6e8f7929b3546208440e89b10f3a727c4808fe911e9727e94d91ef393e26c4d51881d104269f48f789b12bc226d44d9845132766b1c8cf952537816b1eaf089b51366114429984d902be05fcd6394a739222214c1a9055364e3e640429c5f2e62398c92a5c9fa53647bce4f91ef2cbe4a6cce389b10f3a5c44d3e5c9fb93e1a84351937eacbf05fc174929b2cbe47bc4d9815f38d61364a599aa5136207b4a9d88832e921e74b889c95358a5f7c29984512dea56c4af89b2724863efc4288f81012640e48c9906906f219d448d915124726a6c3769bc0b5376a6c1338ec5368a44d4b7857318f3a220c4d984d902be05fc7e691e737be26d41bc842d0a661144b7a9731364e3b140429be9075d6e2e3a493bea057057c815529ba5361a8c8f786a12bd654f44d85075ab0a41d4b899b8aa5374a6c3d889b0a5374a6c47999a9253623ccd7d91ef392a057c2999a530e626f7cc5786130c1218348ab9cbf23de6f7c216815f2e260ba47538fb9136271c4d648e87208572fe4429c3335fa3a9c16e91f6b4a74a6cd7d91ef392a694cd7d91ef25367254299815f11e65c4c1749bbf1f7201344d89711397e47bc0af8fb9392a14ccb8992a3267a50e47b75a53910a6f7c1ba8f97085a694c4d859a99366245c4d85a53808223ccb8991ef392a245cd6488f323de7254299815f3782467c7538205221e022428f95f7386604c4acb5ac98a66057c0bd82dd04323b5ce27981539796beed7d87b113616beed7d86a123de1a8caf5888510a16beed7d86b335921d24d295ac9b59254fc4d85afba53626cce4689b0b5936b2402086b323de7254d7d9c61110a6604cd48f991e165dacdaa953b27f248cc2ac829b026a434c99c976d1d920dd4a295ac982f61acccc05a9b85d214cc0af817f09b26a6c9a6809301326b24955958ea53747bce4a91ef13624a6c4d984510f6205fcdef842d2d72010426c815f0a6664eca9295f113666f048cf8749389e6c9c1039b41010a717cd3d9234aa4b221435088f10d4657ac4285985b30a22ca94dd29b23de26c43d89525309a57aa94dc6bb23de26c40bf929b0d4212c4da393492a766ee294dd1ef02fe26c490d89b525366d1ad62c9b111de23c4d625827809641d2d62d2590f023fa28a9c74b28b9684ed099aecae6314cc0af934d350e3b5ce27933d1cfe5beae5fc21d339e72fae4bc41b392d684e3db9a12b91363647439870a48726c4a1892431f7e5cb280ed01d39117436215978ab02700d4c0951efa3de7434b989153096a676ac23d48327dd3c669ba8f1920715cc6b9891ef136222249f799daae6347bce86856305360a7c4da86bf12ae408cb989d0d23de158c4da89570d7e408c153829f05360a54c239ac5304e0de4e3e9d0d23de158c4da98271056477c41493a722121afc9ed9bdd12de259433b895720460a7ce859b6337e626c444494432eb2433c4838f9b28f251cce195c7d935602242158e7338f95cc64d997312e8a13640af831704e26aec88551dfba1a47bc2b189b512ae1afc811829f0536477c9e691ef054e52dc8f79d0d0ace158c4da9827105220acdee896f12ca6b029e6c9b32e8a6baad60dac11361477e8f782953a1a72142b189b512ae1afc811829f0536064cc23874913665cc40af89b1062e2224c1a93b3221609c2c47c04d311d6b063d889171fd260a447d9109358145fe8bf9990ac232054b0851e389b6478aa21c82b2ffa1afc415882920be4f6ce858699288547be8f791df27994cae175932aa3df4f34e8691ef300a516402084cb12ae05fcbe09a6f02be14f426c86bf1d2605fc0af853d09b211449f08ee32be226c4977935f389d3a4e7498041099605fc0af84d90d7e467ce0682e92682608caa999ed085672f47b98085245a48d431f9c1d0dea6f72749dbc520aa4604749953b26e6482c1bc842b382272f47b98097237a48dc37a961513613a4ea2c80413a1a05fcbe09a6f02be14f426c93cd0d7e5d14e4d923735d609c474b8e9332c24d042159234a3df4f344ab9d0d02fe5f04d3786bf28b247bc8a1815f0a7a1144ad99bf11f7e) (ReplayFast.packedGroup 6 0x5d344da895722d247142159cd9008233344d89a1310520de4bf287b119c234746cd93f9135e0b040bd8c451b9a6e8cbbc956517723ffc2699c092a465b7cca195531ab6657c9a293392f5a654cbe7830f342e43041a995a1229e3b4c6d597eb215a666481e920b0b625c9ad81c903360554968e2842b00824fe44d782dd02f626cc0af853d2a4a132c26c9cbd267252caa92c9b1238a54946ad89b302be36b4ba689b539b23334d09882910565f943d88ce11a3a366c9fc89af05ba0b040bd944b188a3734a098bcd17723ffca919b4b3046657483380bd16926864c9191c732be654cbe790c12b42685cc5997aca0cf4fe44d7817b05ba4a32c11d823378a134ca445525936614f421580410f625d344da93f9135e0b04e049524a38b5d344da89b1342620a441597e5218e34c46708d1d12ae366c9fc89af05ba05eca258c45120247148338d5b20ae2f34c9594b5122e45a4880960b1e1a551cabb8c1922da5b7c5dc92df32be3c748609cfb25c6712cb26941d2ce652c405e8b49305242dc4449a23166a4ac466b9a1d39da34e4b1f8d9f25363714c4f8db11b5660d4a0454b193625d344da9a13105620a4a5a89172aee2404b0593f9135e4c244ab82dd058205eca5890c920b240ec25a84a7096212ec10a92492b962224bbf8f6f2a6a52640a6953b1e565bc2a5ac90113621ec4ba689b534264fe44d7817b1366057ca44853d296a4d1499c9aab294e6eb2d09d74d136a4fe44d782c102f6684c9b857e5ae9a26d44ab93f9135e0b040bd881f342646ba833d74d136a255c9fc89af02f6419cbf29a410aa6157c20591af30a63e9aab2dbc72aca5de2a92c9b302be05eca92817b12066acca44993b296954969e184d3291252d499c9ac7ad1e725ac9dc1b706a93e9e16e817b0f3e2404d2d97792e2649244d9815f296a6f140f393392c560c5c7d35a13b1ae52c2d24cdc51b3e36c4c4f58179ede5e9cc0b4fb7b8964304ad0516f83ce45ba979cdb1211a371c9795c7191126194d8a589fab82627a74cce9931e1522e0f4948aa2ff05ec171918122fd727e74c80fca9170b8ca454f1d9e3a4b0aad0cd31218e568282bcf1d259572ae04283d9075d467625a9750ab4f68fca8e5bbbb64a1a7c4da8957364a1a5cd8a55a3a346458aabbd1a32aed4e564d888890b624e52a29c2070d726baa9f5c69738b56ace188867712ae6acac6dc9b5103e636aad0d2e32b4172ee4d98155093a4182af2d2c721195d36ba687b113615d369fc89af2e9a1594af28f97111226c2ba6d3f9135e0b04ba655e5abca1ec44d855e5abca4fe4e5d93eb28a626bc1ba82c102f6158c27895a309a65de44d85453a7f226bc160974ca7d74fac9fc89af39760dd40bd95e50582514c2b184ed2b46134cb0589b0a8a74fe44d782c12e994fae9fc89af27d6285c29a90c4a7d74fe4d2289aeabcb57943d889b0a2073ec4adb55e5a7f272ec4d795e502f60b044d9910308b2115c88b93eb09da15342ac83752b46133c7d880892b6d440e9fc89af2bca26cc298837539760b040bd842b2206514c27895a33776134cad39489052e057ce4d5453a7f226bcaf28a17136614c486255e593664fe44d7817b2bca514c283845908ae4672a29c9b32be64fe410689aeab4f0dd44d7817b0582568c26780412ed64fac87d82e52b4e3ec41889453331557969fc89af136614c4d17596b9112622a8eed7ff1b8a4634972963f2c9a367ca0c8db123b972eee5d93f9135e0864bb49ba313615b763a8888b2db9457e4d8915f22c972ee4d887b111124fe4e5d89af05ba65ac48194932bca15947cb572dac465eb413f9946b2d74fe4cb589b313621ec448189af2926116422b911705ba4a32a4acfb1292a0ebacb5d96b06ea5cb40449caaae5b26cce5d95f2b2d772ec9bd89b2b9774fe410689aea68f37348c6564b8f6270628cacdc5232948b6304922cb95713c4e55581d8e8e1d444e053a5a3464e92e73cd9b288d58deb1b9ce71f8e27043a390d69ddb3bb4bd659ff923667faaf8d1a336493b5eb898ed6a38326cc0af8533238257c4c0e52dda5ba592ce6f551db4ba738cb25d1c52c9566ee92c99bb24b95686b2695a0b5fb4bc4d7e5719a5f25c629e3d44b32553d56b94908c9f4b512c7d24f239b8a42348c69728ab435074ad05aff9b3e6bfaca9cce113624b7cd2b951eab434bc4b399afda5f25ffcb8cd08d1b8a4bcada3d52336962d248e39923179a6862979d18d258d42fe6a790bea62f4c5c6e15419a8324bca94dd4191b6d5706ae092f2b5ff57046db52e79a7a4b9a96bcd3d1aa9401e80392d6a59f4b3c96b52f99bee4be2964cdf725914b1e6fb92c6b1b337e497c54c19bf24b22b94cdf9258d661604591f8ad8f240cb635521a26a2554a905155a2aa6612b85c54309d65c2acd1ce473345642ec8589b4a35746ac4da5c1f9ca2707ab22d6451d225ca2ba2c9eb2e894cae29d932aad9f0bacb6752e18d724b82d68c55735a16af6d5e89aeb597391cd654e879d0e26bae8add151369399e73389aeb56f080cd5b5995b32a26babfdc2112ff547268e494c0a4af132492b56538f6a594a8e4cffd23916dce05f9b72a2df049c8b753f9a7f263644d898ed0082245cd7f873123de725494d9b470f625a4cb8c9afd34e647a4af58565081e493cad093d52f853e967d29952b5ff)))) (q (q (ReplayFast.packedGroup 6 0x4b8c6708dad13663354bdb8fb719d66aac6de8dbf289a622c24e94e7212d6eee9459bbb135d460e4d682e302f6522c8c09bbf209204540879288b77726d4d5989b339326eec4d6819312ae710cbb082e32916460c80f97312f2a10b4915528ba0a2717c6668c4516664b2c4d68bcd278e6d2c5a49c031356535cc7e91c732be34749458bb928966d7cbdb9aab1f4e356c8638d31200e3feca8f90c125c636b44d989b51b36255c9b8920b2ec2710ce178d5b38be33346228b33259626b45e693c736962d24e0189ab29ae63f48e3995f1a3a2ee4a259b5f200e3feca8f90c119aa26bc4da89b119c25dec675888909963354b66817b135634746d689b339d262cc98682bb2db641247b9822f049e6eb4bf581bf32f2586cc759945261170be6e695a1311636f46df944d2f2e23844d89cb7226265acc14888912e6553c316886310de58da945dc5f135626d44ab890326e219dc9459c2f2c12482cdd5882b2d121dd497e89b123464574444941f1e6e48548989774b72b6e544d6573192ae710cb5b5c5f936226ac7d390b69f33467c8e8543193621e7c3fb8911286151ae340898311b2245ca355333935a2f349995c91a18e691ac9dc47f08fa4a0a7d3ce671359614e74391a0aaef55dc4d754a7af6e6aae69890c72839400659989ab1692535c80056f1979a3b4c4d64f2ba89673da999d44b26655fbe69897eea93366d44da52f3a18e691ab8cd9a52635622eb398f9d1b364a6aa8dc9511212546ac51cdbd1b7e5134c5188e11126622a94dcd9f25365c64d09910125f236b49795be382a66f8adb7c09f0a7a6dbabbfc9b512ea2554407987cb53f3c44d4f54099f3a65fcb8c5169936a255c8b45a1d9b7a657423099ceb01f603c4d55a2385ba53d2c07c5d9301d52c698291eea3bb3494d0196731a62431c8ee4f1d9d0e499aa45c17b29153ed669890c71f6972d63cf9cb4aaef47bc4d65547b40659ca786c79f2ef170b699e9c2c9e4763646cd97ff1e45415e82b89aea96b1a8c3d588f4a6374c4c98d5a03a18e680a82bd8a932b5419e86392e4b7c7052cdf15a8bb2520eb4d4583a8b8931d24e24978d31913f3e15d817b1f9d51f64d9891728f9608e9f797bcb0d326cc46c9868a07b61d4c375999910a4fcabf5ce532fd573663389cd89cff64a473f93d0afd7396c9c989fd318d7326d4c9cc89da7700ce20532b89b64caac5ad8b5135d650e0ff82bb36a65fdaab2c2dd03fe4edaaf3c9af2c9e51a2d4fd45f353e588ae42c2430452540ae6cc697287d54963698827240d580e6028c1921ba580a8c4d3bd0f3e3984e8253078f3e21b444493eb10b9580ee2097f4b0eb64548cf9874b2f31924cbc5aad8e9261d2d30c6d10d424932e5cdcb934c15ec6a9891f13a0963164159c4cb04f07a4c13514785ba451aa87c15f05ba14ccce7592f8e9264ba7c6c2bb02f6071a916d22d135d651e29e81ff05ba057c13b9946b99b26bca67932d0d961d249a1960eb70726bc4da8977361a6e0c779579db28a5e729f5c90527d67332b02d60513563e34a8798c52f613bce36599809f832214aa54ea58d463a92776d30f1dda3f02e38c7370d36589a864cc05219148b615d905ab22b64544d7578586ea5b6a864d9b73735477669c91dca6a34d447b75453835e4762bc1d2cd200d46f60da8354b6430b3c39b81c4b9fb737cad053958bd666128cec20d34414c266929308a4d73dcc824926aae4f33348c85ae7a8ae3f0659989ab16923f02c38c6d330e1700e5999c0313555dde4059624b79f33844d8995f2f9e7284d4b97aab7374374d3c4f19b4fe3492882c9b3220a4342a3dd07f28f5591e4f9964714da574ad03cda1340d627e6e2989eaeb75d6c9159288a66f0dc42b393369f83535c7e05a079b5a4bd46d88dc725924234d0392c6afcb368494d56e1b2f64c3a8b7ccd5216e3332a2ad2a90f06228c4684f0fb4fe6514bfa8f071e1e5152b8cd4192e31618e67089b130c63f02d09d5c125ea44046d6580f8c8e603aba6c81f2c49432e97a90caa61333546989287208a431cdce8d392c9a59cc9844fb79a3a654c7db528b936a20a49455afd936636b4aea9afca7f34fe4ba689b5102a684c4d85309affe58fcd2451c5ab9a53fa9fcd74d136a255c9fc89af058205ec4d891c51f021ec4d098379105620a4984809707b245bc48b9b032dc25f9478c804108565674e55814d38da6e6cde7902d09760854a6357e5ae9a26d44d89a1310520de4bf287b112ae4fe44d797770a86408cd739727233a4e52b70d74d136a26c48e296e10f62684c415882922de245cd818bb92a4644044ab916906f25f946ad8f8119c234746cd93f9135e0b74160817b188a3734d2d97791ffe33340209cfd22da5b7c215814d32be72ace3699532f9e0c4478390c1342e39acad08dab3642057cd7391bca2df47144d896e12fca0f6404b974d136a684c1bc808527f226bc16082dd22de3964729895702f626ccbc1945325120c64020842b390672ac1888e6b219202f488b98291ef65e149169c70a193432407e8ef30aa212c42ae8129096a6ab4b014ef3a19203f47798ef5023204a42b49307231215b2b70d3f9135e05ecb7051c593625d344da93f9135e0b040bd87b1342620ac41491c5008210aca92891739b2132cd819c85345a4f0caf384bb066a6ceae6cd5252202) (q (ReplayFast.packedGroup 6 0x34c49719aab25da628caad9191199a21b4b5998c51de620a47f45a0798324374b8b955b1a4a34e47da929b217e618c98857279ab65c9cb3997972ffe4a6c6cf9a071b9a36c4bf79ce9313e36f46df995d093a538cd0e8c1930c568768e989b0a31324048c45aeba33e64d293ad0c71a62347459989ad13565a148f792cb179a4f1c6028c0d3806717c6218f2b36964b44a22995f2d4a430497189b51b5a26cc34d90e926fa47c44819275357a081c60c919f02be4374b789aeb2fea027466b966535564bb4d0e841b06e269acb8e89b3135a6bac04e815f09b25a54ba29a8320395c768dd89b0b43b356cb9396832ce65e5cd9294892ffe367cb4a97451b626a0cc4f9bc53439717e68e89ab2d0a535c5e69c0316922ccc96589ad278e6d2c8f78c05288a30348038dad136626d4e2f98b321be512c0bd90c925b25a94860971d1b9a5684e2f89ad2d0a47bc4d9841b06e269acca190c71a6234745a489ad2d0a47bc4d594d71666717c86f92cb179a4f1cda58c05288a401c6069c032896432496c96a521824b8c4d99c4b35564bb467089b1083669ac4da971d1b9a05ecc5998a32bfa517cb68994522c633ac35086a319aa5e4466659438a7a057c16e81ff328664d4c639a23013a649c11d823937a956866ad9387199a5edcad08dbd1b7e56bc4d89b85357257f29c3db2312021e9c43694b50d425eeaa46db8523a66ae6b689162abfb651c7b958a3b55a1d241b88d1d1b5a26cc4da8d251f6a5ffc97a92f9211a483c96398a32bf9649e0bd9b5303d20524c938f6f0092668ab8ec9ad316626cce74971d3572474c4d85a3788aa68da8e9c9ab241e1b2cb1698290f626e141bc8863372258bcdd0872d23a65232d5cc4cb39d21364c599257066e159c20d837135724e1cdeb841529223dccb6d84372abe5bbc89c9905007208acc2c967eb8bf26d4b4289ab26fa5c748dd89b0ae3b26b416e89b302be14f4c9a809d03fe688cab289ab09b2064cd5d971d2e8a717c82499a7096e12d4252967f061e5a3cbde8e5f046a26c4ae4952d236e71bab42cd9b2d0a26cc82889ad2d7e6172828c9ad20a25a14b5e89af316626cca4590492a86356c9cc8dcd16664b2c5e693c7180a3034622944b17724b0cc9b89b136965114caf92d1135642dc6668fb6aa8726bc15d817b05c66104a81841b26d250ca9ccc9b3135a26bc8bb817b13621364b4a9c99273212d4a779a3782b60824d1b54efac9e623c7b75399935e26b417189b32bce51a422a815b04124e64a7780ff20c2550cde291fb020a41241188243048a49ccbad8f73085a3b74a9556bd935a26d44d996852d7a26bc8bb985d292726ac4d682e31362240ce4c915d2c5a524cd9494891052417c8d1941320fe3dec86696951f36466c7b756bd935a26ccb42985d136226d4b5e890322c644dc34b869f29e226bc4d6968505c6034c851855f0aa610e44d989b108360dc48bb97af0f6269aca449b9525124da408789ad1f7645c40ad8f7329be6122b42cc4516664b2c4d68bcd278e6d2c8288c05288a657c9688c0d1692700c4d594d71e565a944d78d3113665a145dc944b34b2335cb669ce32db25afce7e56d9983214f40af82dd03fe437473399352e2e356cb9396d933e64114973988b30c663a2e7ecc4516664b2c4d68bcd278e6d2c8288c05288a657c6068b49380626aca6b8f2b2d0a512c5dc9a5919ae5b3496896a539c6366c4d78d311b5a26cc68e90c72cca4b8cd5592ed39fa399c4d65cfd9ab65c9cbcb9673311665fc6cf8dcd1b6273a4c4f994732b95a166cd8c4516664b2c4d68bcd278e6d2c8288c05288a657c9688c0d380626ac79596a5135e34c46d689b32d0a306429e815f05ba07fc86e99472de264d4bfa8cd72d9a738ce7e8e67135973f66ad972739be411497396d939fa5b24c4556d9adb23732b42c9b5188a2ccc96589ad179a4f1cda59051180a5114caf92d1181a700c4d58f2b135e26cc4d89685136226d47fd89af1356159c481915d22c61a5ca7889af1ff6311459992cb135a2f349e39b4b20a23014a22995f181a700c4d58f2b25a25a94ad389b11a6234748639c4b25c66aac97683710ace240c4da91630d2e37342af85531366101444493070f62716c66696e727ae21747d78cd51236218c437894d28da5e34c0e89c132e2435c7c38d2501423ed494483d335f95a166ad90b711123334b428fb71b9a4574b1688291056417c83f91a3238953c6a7896ac9ff726b47fd89af0576531ab64d9f52f2e21a4b6451c58ce2484c0c982dd306a1bcc37696149ff707fc4d75c5f935a688c0af82dd328e5e92a36c88927ae246ca3655a793623384ad35727935626c4aad90b72e4d41464d889b520a267bc4d550519b36414410389b50d7226cc29e89ad135e0b740af82652db2373459992cb179a4f1ce2f8c1927d22d24e0198fd18420274d118dad218e34c459992cb135a2f349e39b4b200e31146668ffb136a1ae48e2995f2a3e347486092e3135e437411f8241046e5eacbdb9aab3566540420d837137aa5432d59cd5b2b42622ca269797136226aca6b8bcd135a2cccbbd952b356672dab6cc09d135a26bc16e89b303265d1425a96d928294146828928b377626b44d989af291626d44ab97613886521c84b5731b1665b6a84bc9af3166651c7b94fb7a18e34c468e951f2182) (ReplayFast.packedGroup 6 0x437cb318c19135a512c5dc8bcd2fc6335c67092cb180a4b349e39445181a700c8649a3f34fe737c86e9b7b1886618c6939a030d421a8c83b978325b2654cad390671b9a106c4d9983f30e25ea429e97eb3686705ab7bd16311fa5bdcb4289b1111e26acd7e89ad136a467c16e934928ba47dc36986d10e5a6ba4bae56f7936a458c47f88fd111e207cce987b121b2246c75388632d3a5bdadbddafd237a1a84b4289b50d4641dc4d689b103026dec4d59663111e106c4d98f0b05ba07fc38d871d3002676c7f8920726ca4c9c0f585530abe02848a2942d21ae0c3c764972f327a193c1d883fd24756dee4d594d723a62d245999afd136246ec86f92cb180a4b344d68bcd278e5114bc18c0d3806512c86492d932a6569cb42966318322ee4bf18cd719c268fcd3f9cdf20ce26cc0af90dd1b9a3dfca2f9b7b135a07a44d594d723a62d2459990df1832512c5dc8bcd2fc6335c67092cb180a4b349e39445181a700c8649a3f34fe737c4d9815f21ba5e0c96c99532b4e5a144d8888f35fa26d40c086a10d464dacb68907709a2366cc008c4330c6349ca04906734064bb4a2f91d321ba26b4a2596851356535c5a48bcd180a2ccc16c82eb293260fc6668d1d25764afcd1d929aa8136f143d89488b6f74bec8b18ccd2da24c3c0bd8d271886680c95d9ae936f626d4d7e916311fa26acb42888f233e4d24a2e91f70da61b44396975cb6f7474cd7e92fb199a26b48dd944b17725a1444789ab29ae2d245e68dcd180a36b459999d3307e3a9c68e9b7b257e71acd1d9408b00326b416e81ff0e361c7486998011fe1598e4da86cb2cc61d242f69ce522a663248d79c931fd2192c4a694fd22c561c64d6944b1356535c5a48bcd23a63014d7e9685136a2ccca4c9871199a1b4495d9af11a3a7242c38c9ad289626aca6b8b49179a474c6029afd2d0a26d45999499199a4aece488d1d30e24c9ae48dc911f3a3d1ce35d2bf218e42fa8dec9ad136646f4e358f6922793acebfe8eb2aebb26d4907975d351d6ba640f89b4aebb218cb7bc9c120de5bda8ded6851362223c4d59afd135a26cc26c8337136a05fc8de9ce92eba057cd7486d3104e17a4a0392070a866f948cf909f26d96f968c098350c82728cdf289b52a366654a185be58c9e6b1cceb8f72b5d326d48e989ad237a73a44d5968535fa5d744d989b137626ba4c02881f02be05fc265888f09b20cdc20d87b121b26f944d887b1103e23bc7f487812d4641b48c798f106aa54ec1b290e5221606bc0d496c2b7cb6f943689a6126be14f43029a06b7cb132c4d8833708366bf4df28f7d061a5c9cd9c5be593565a14d7e89b1307e26d48e989ad2eba601440f89b32e12057ce7492570996223c19b841b37ca3bfc3c096a331e20d5401c90151ede6f6cb5b949332d2442c77485232e164814d72935b385625c44b3919f1f165dbc31f5be5903e1ec486c89ab307e5c240af9ce902fe132c19b841b1ee26ce47bb80450c1e3dbce3b927b37ca65a49c75a07b06a70cab93c04506a96ba6b4289b1135674044da51bd935a132c4d59afd136626c419b841b2d0a26d4bae91bcba07740cd7451bda3e205fc874869b22ba421cd5a90773a061e04b5191bd29655d760bf8f0b0ace5d72b32da6b2db565a689a837f292702041019a8aa3a76bf4e4a9684a86350c48375c5f8996114ca375263911e65e2dbdcdbd1b7e51344709b7a9e5730144d68b3325962f349e38c0d38063caac3dc7ad30f56bf64d89afd136a5d34b425afd9cce26b2ad1c9032b454a6e94d9afd24c642faa29d1e521a606c4a294f479b364a6a9c7c81f336a61e4ce791d8b1831b4cc604fa59f4a26b2c47c0cf311d45be8b78ceaa26744cc9c78f46ad0b5a144d689b338be5afcc2e54efb46e53baa67d19f1d1149d6e748f72ad0b26b4b4289b338be61743a489b50d9626c493a94cf136a26ccb429c5f24ea26b4c2e89b123a626d4b4289ad38be45dc4d99275292661728e9d8b32916474aa67db8523e949d64d6985d0e921b2c21c841b06e25ebcd359275299e47d40c09339399a052c7b9804b26d6434c26884cf022265a293ac9ad13624cdc8dd98b329163dcae2fc9ab38be26d4cf789b0b8bf366c8638d1d1356535c5e69c0316922ccc96589ad278e6d2cb4291ef180a51146068d311b5a26cc4da9c5f18864b44caf8f2b2d4a430497192751772512ccfe8cd72cca6aac9769727218e34c468e8b33135a26aca6b968523de4b2c5e693c7180a30345a49c031b36717c6218f2b36964b44a22995f2d4a4304971927528962ee4cfe8cd72cca6aac9769a07135a5a148f7841b34d6431c6988d1d166626aca6b92cb179a4f1c6028c0d1692700c6cd9c5f18863cacda592d1288a657cb5290c125c649d4a258bb933fa335cb329aab25da36b44d989b539d2602caad84cb02fe73a420d9a6b06e226ac3658749325e4cb447688ef11e244848248f732db65adc7c0913537420c44879897312d25ed479c8f4f136272e499d913128ea3dd44028f5f008a2904923555b983214f40af971730c626c4aad8d2734864c4498997ff217e367c6d8989f11126574c75809735d66222d03cdcd340e26b4b4291ef1a3a2ccc4d594d725962f349e38c05181a2d24e019c5f18863cacda592d1288a657cb5290c124ea512c5dc99fd19ae59944d889b5218e))) (q (ReplayFast.packedGroup 6 0x26ccd4c888932f26ab4a6183750f623734d079c6738c2737ca9d85b108266f84c039b18b41f36b47da9a0ea5c347fc1029684b633668ca175be1935e589ccc086050d8e6bb2cadc9af0e922224c33881710263fa4cad96271dfa16c4df09b38b36f66dc4d9985d135966decdb9b1925c266dc4d9968536de5c14a5889acb36f6dbcb4289b3135a52c4d8c89ad13621ec4b4289b3135626bc90786cb2c2e66dcba6881f2c9e454c44193f510ba4f5cd3659b7b63226acb1d8bb916662f3496192cb180a4b347ff9445181a26b4a2599b73736310c9689cf72d4a569c6709a3f135e1b2cb42851f13620dd4db789b3388a474cdbc950508a2141c9c39b97199a4ce466a8ceb328a052ce66594593665a14e22933908a237346cd8d1d36326dbc1ba91d31ab6147c6d697ad2db6651402591dd1b7a117c2329585299e6efaa82d68536de423aa58c20d2be6115c22c9992a3a76a64c2091d308ae141c8e751d38a62147c8e98514ac9f25344b3894ab6df26c44d689ab2d0a6dbc4d99b190a06593cba68565135e52c40af82e909f2598ca8289570aca26bc35f95ab104a3fa4c045505a056673ca8282733991593eb279b6ea3bb4b748ee564fb6325a144d691ef1366140c27c89ad135e0b8cd4c922d2c9e0c64d9f8e9d3a0d6dbe4d689b302be0ba4d8c96850a0613e427f850109e26dbcba6841b0aca3da44d79ba935326104a6f93a11efa0c34b7c935925f61a8435198071fd241dcc1391bd2b0d4bee28084ff2df213c4281957b3752458c97d84d3229a0d5489599bf37c606942348eaeb6df6c64b42957b0a0626cce229b6f221626cc0af82e926a146f628084f10d9646f49ca9bd4a6a31ec4e6d9827300e23ca8e7d841239e3dbaa45c51f23fd6c66b42837513666c64b42851f040a47fad8cc9b136325a142b2948b0ac61ec49a88a1727fa6e9cb12881d23466c929fec9b3135a47bc91680cf27f946366988d1d1b5a26cce258cd5355633acb3997ff25ea63648469729231a37146e38dbd1b7e51346d8849d29ce5e72a45d48b13614ff68bb9b5aa91726b4b429b19291665442b288832c4a05ec17187b106ea26cc9fe9bdf13fe3c740f2883d20e9522e4d69b1902f60b8c4d9948b2d0a15943d883750ab2285cb5598b313595aae9fe89ad13fe14c4b5597a3209210d494195a908de5db483a53fd935a26cca45968505c605ec8c096ab10aa3e5c78ec9b3135a522cb42851f3721598e2b091bb135d6c664d89351135e26b48f79b190d421a8c7479b192cc64d444d6984108365a142b089af0d4626cc0af82e90a6626ac1ba91ef081e60fc78e93fd339e6fac2779bd526994ff64d786a30d4226b48f795eb13561ec444189b32d0a40acc20933d0836601c0af82e90a661cc4d93971333f6493c7ed906d24b23fa47df93fd26b26e1acfdc7b1135a47bc441902b30824cf40af82e9040e5f0c7be878120da23e4cfd90752a76134ca8c939b03524762d8cc9b3135a598c0af82e92d0a14cc8159351135e47bc4d59b19135a598cb429351136640ac4d589af0e621584c20933d315d6c66b129b190f623a1caf58207232e3ddca8299cf377e4cf402591c0b15f26cc0af82e90a661ec4cc19197315e736ca8299cf2381598e4d69351135626bc8f786b32cc66c664d79ba72c4a6c64d3d5663935a5a14b3189b29d0721b47415a89a5aa6c929a8c9b126a26a24b4289b306ea6e9cb12881d2ade6a249a8968513565ddc3d88375135a147c4d99b7b0ac6129c25e901f2c764dacdc89bdeb6f76a249a896852c4a20743d89ba72eee0dd44d6851f1366737ca459bdf2e62468cd92556f935a6a6428f902b040a6bcc96a8457267a6764026956f2e26698cdbd5731935a62ccdc85cdf9356589440e9ba739bd683ed078f22a6a326b44d996632d0950be35186a1285e3dc4e2b8f7d06224d42a17cf790bd620843648f6f330a6f52e6fc9af1fd2223c3a485ed32b647dc77e85b1367217fc3225a89b51226cc4d696852cc6737ad44c9b32d0a26b4b318d5b35326a2451984fd08ae6decb4289b31b36373468e89ad28962ccc9658c05259a2f349e39445181a26c486383750a62711469897830a3e46ec5dc92c321924b64ca990c125c65934a179731188550be68e89ad289636b44d99cf738966aacb3997ff25ea3c8c6de8dbf08c6117c232849d25065b6c9a2942eb5135a141ba851f35116dee4d7964f24595cc6a459730b9bf26ac43489b10f6241cab31d8412cc613f48e7933cacc74dec8e9dc1f32715bde12582472c1d6ec68f789aca37b20544aa95aaae0b26bc8f789acb2a31594bbb5cc984f226cc0af98412e966a64e64933d1ede537ccb6910b267200fc0259cdb32a2155cc9e9217024a5c1426b942eb2a308142998515047608d499d81c703026542b42d685136a46f440f962513616bf64da894d12ce48128ded1bd135a26ccc2e9afd37625a12c13d827135946f64d691bd35fa5a144d989ab1362057cb7b91bd1356535c8e98b49166626d4d7e89b12376437c9658c05259a26b45e693c7288a5e0c6069c032896432496c99532b4e5a14b318c1917725f8c66b8ce1347e69fce6f906721ba373435086a320ee6dec62198631a4e680cbd487170e8a1d348d7894d12a262fcc3857a9a37a5a144d59afd1362223c8e993f329ae2d2459989b52376) (q (ReplayFast.packedGroup 6 0xd5cc9e8e7105d66efa73ad0e5236254ecc5e939f0c023dccd9c8e751ce21e04b51835ab007442cc9e9802a5c35a142b2974d13616896ded8f72b397593ccca89c0a8bb1d34a2e50e9935e47c487499cb3055596640f9685135a26cc28f89b106ea5894b2c845908ae6892854c9ad13665a1485492e12af61364b4a84513852391c19d9af4a2c33e948b05917a58a3704c8b908ca5cf4b9c9a392c52006645c6cd9316ae2f3704c8b5cc3a18e730aaa6d4d53735590e3a49642a9835934b3994c0a4db59cc7aad31b39cd68eed1d9ce6a34352d43d38e61234167f64d68bcd33f9739ecbf92f531b24234b949ce7268d67f6a2599fca9835ffcae094c125c63d52854d0a913665a14970851f06ea49b2854c9ab215226c4444968525c2158c4d7954d0e9226b4b8b89b32d0a147c228969506ea4dece1495b935f20cec0cb82cf39d2132c01c91211eba3b64b6d50a993665a1497084510ac242a2b8bc9b1135666dccad5a098aca68baca4c9af0aca05ec10682bb32926822d2cd2e32e51663ecc79a5919ae5c5ab37c429059a59ba779cef3135d4f1e96593c7135955164d694cb2a894d1e6e39346a593371496454c19b8a5302971cdc5268d4b9e6d08db0a633367c98c56cd99ae5b32c8bcdcd322d63666e698d8a5f3373497c52c59b9a4b12860d0c125cd6976d2e92e2b0b7616c97152e5b0b64b92c91d923238d6186c3099f2a1c7467c8715c05b80a26aab2dd65b136545fe8bf89acad831164b604ed7922e3b5ae16dc2d136951eea3d89b4b91372244d74f8f9f4a3e3ab92d4c52e4957a6af49bb09da73b4c4d65525aa4a26d2a97c7a92a5d6c962289b24b7176e2c4d75c41b88226b2cd1ce493345707e7259c1eb5a31374d685acb9cb66b2a970c9ad13624b8495e927f325e26ac98289790d7255644129740a4ff26ac95e89ad25c226c493f99ef2d0a58b449a882906ea5c6cbbd9cc52b466d4e0bd851f261a6ef499698b32db64ce4da9803f202e0934ab6527fa57a26b4b4289ab398a15948f789b3041a57cc22b84592cd60aec93f52bda5c226b44d892bd325e26acba699b72d0a1b2c3a48e89265a454c2b2820d2bfd4af660292e116664b2ccdb8b491356535c7d29b4b179a4af4c7e91c7135a373467089b12d0a36b49439981188a3caccaf92d1347e569ca2b99812d0a26bc1069287135a26ccaf9845708b259ac15d927ea8af356c85b977b33de22243d88ccd32f258b468e951506ea3354414851f261a33acad19bbd1b36515c5dc92b330ea3c3ca6191dcb25f5d34b4289af041a15944d995f308ae1164b3582bb24fd454ee3385b122a61d2436585ed111e64bc87586a1213e7124a038f4127ad660697089ad13625a1436587491d1266044d989ad2d0a4b844d891bb0d961d247448375250e5d2c28f8f5d1f220834c5995f308ae669c96082d705ca440ccf789aaa20769acb6d936b324e133c04091029f2326ac97089b10e921b2cc9790eb332a1a84351873d11121ec482f885d1f224f5c43189c121023c9acc0db852a7e60a4cc096c722c54a1e6988c0525c22ccc96599b7169226aca6b8fa536962f3495e98fd238e26b46e68ce113625a146d684f10a024a1cb4292e10a0613c44d689b10d9646ec3a48e89265a60e4bcb968513624b844d989ad2376140c36587491d1213c4996983935321594a5590eb0d461a84cdb89ab2d0a3d7428184ff0a0213c44d999ef11121ec4207841320be599442e954128e26aa48415797aa7e5232943c9af188a1594795995f25a2356c85b977b2b4e67bc44487b1199a58b468e930d377a54549438cd52f6e20a4a2b95a319d66aac5dc98b32ce665d4cfe97ad1b363e74787930f2ffe5e5cbf790cab44373142b2820d3441654e96c9952a5a3657c9689952a5c34b84b42820d2d0a0dd44d9968529164b84b4289b134fe65442b29829135a05ecb42851f13623d741ba87b113664c34dde96c726725224ab95a7fb4fe4b844d887b111125a144d985312122463659992cb336e2d244d594d71f4a6d2c5e692bd31fa471c80389ad23de3114caf92d932a6366c8638d311b9a33844d896850aca71c47ae954b1ab6347466690c125c659348c6968506ea2f344d689ab336e535c5a489b316664c34ca3945736be2ee499c8903291255cad3fd6851366147cd3f99b7135626c444487b125c259742f699ff2d0a2ccc9658b4929ae3e94da58bcd257a63f48e389ad1b9a338480396550aca65441ba90732a965c4440e8d5b2a2234744318ccd289658dc96d90c932a64304af892e1135a05ecb4289b106ea147c3d88fe9364a458cb689730abe331147959c4b2be226accdb94d71e56335467590672d0a147cdcb89ad289634746028bcd169236b45998bb9316665d4d2c97ad1e1e73b49878d9b34064c6cb26967328323c8ad3fc37523fd5976b42851f16664b2ccdb8b491356535c7d29b4b179a4af4c7e91c71b9a33844d89007136634c42988375218e59748488d9b1ab671c47ae954b1a3a4c34dde8ccd28ae4b6c864995321824b8cb26918d1e56437cc158c44b8e315947cb52e1ad0a26cc1ba851f25c2338459992cb336e2d244d594d71f4a6d2c5e692bd31fa471c621995f398a3cacd1f89b1135e71c45dc8c05135a512cd2c9a7f25ba656c68e8d253406401c96c99532a3a419cb42851f1eba) (ReplayFast.packedGroup 6 0x5a142999c9b135e3a1c398909506ea66dc10384fd09de56e49a78f9938e65a347ed86a313625a0c7f4906d1eba5c4ce2b9b2737d655f2cdbc9ab2d0a66dc7699c9b06ea26b484a9c89135e1cc474388851366057c29989b10f623d747d1840f2cc646844d793bd30a546868d0919f21c66664de090b50d7a1a8c7f495eb2762715ca3a83111f066f34c7851a1935666dc7699c9b391226b4854968506ea42544d889b30a66057c44289af1d0e1ec47d196630aae152c2078f5d26be4684ce85bcd8a3e6f34dd99c62b3a3057c299826d0a3e443cce895ed047a08fcc9e9597392e00fc0f49803038e0604c284fa3a2f23a3c35185b11f461804e195095a6be26ccb4285332129726e4d589ad21525a144d9821905ba726c2b285590a9a3e54a7f82a513621ec41ba9625374e3d7440e8fe934c6465c76b9573389e13b482354ff96664b2c4d599b729ae2d247d29b4b215253fc80389ad179a700c7c792d92d0a726c2b28e83199a547c7ca8d1d1ab615342ac82191366057c29982dd04da4d7c60c8dad188a26c46709625374e20746cd95a31772512c7f692b13896513ccf89cc334065934b399ce726364c3cc9e8cf6b9375a149af89b30a664252b2cc2192cb20e541c9840d2ee5596610c824123fd409e16e821902be14ccce89027032247ea9afc9ab2d0a4d7c27f89ad215259644d899ef1da647bc4d7856530521ec428189b32a1e0b740af853302f6726cb639488acb35a149af8ed31356207c44289b12e9a1ec49eb856510ba26bc43788632cb14d7eb4289ad1da64d7c8f789af05ba05eccdc535f903e66dc4428ed3135642a4b4289b10f624f5c42e886f10c64d7c40f888513621ec442e886310de4f5c4d689b304320b74d4380a12cba1afcac5945d2c9e41bca3c9a28acbb26b416e817b33714d7e4d796598d7e5174ce54ed3935666dc5998b4929ae26b48548c19179a700c8b089b302be5a1429992cb1f4a6d2ca7f9007180a081486e8ed334f2672496c96a52cb24d7cb2e89af18865fd4b669bcb1a624e4c4d88ce111121ec41ba99130a3e431c862982b30b6115c5dc8d9b294e103c2098405356e6564cec947128ca647ca9d939f38664eccdfb962b1f7e613aa53cb33336e2d244d594d7135a42a460c8bcd3806458476999c925963e94da594ff34f2356c845953f2c9a333468e94a7336e2d2459989ad28962f348548c191356535ccc78ed32fea36b46ad908b2a7e59cc6668d1d39ce67c4b8c5bcb966666dc5a489ab29ae26b48548c19179a700c8b092cb1f4a6d2ca7f90dd34f2301476999c92cba310cbfa96cd135e5a149af9659200e4b64b5289b30a66057cde582051b5a26c4670983f32263474c2f9cc31b36147c8dd8bb928966ea4c319b750a96155c8d08ccd33e2680c98992ed257e5eb4d1d9622b6eb2ccccdb8b491356535c4d690a918322f34e01916125963e94da594ff34f23b4cce497f52d9a617c80392d92d4a730c6ad9b752c9a3334cf89a03353d68ee24b9be2a34324048d052bfa57e71acd1d5a9fa15230644d599b729ae2d246d68b331ab66dd4b398ccd2e32739ab2ed6592d0a0814b2e9685215208144d989ad02be14cc16e826d26be1534de58559353e15946ad965916664b2c4d599b729ae2d247d29b4b29fe401c60c8bcd3806458486e9a7925b2301476999c92d4a36b47ca8e831a3a3334bdb89b119c25894dd3944f28962074ad1990d3986366c5dc9a032c9a4adcb39930f1ea959764d888890f6259729afd6592d0a26cc2998205212142561ba9094a04f08142999095070670b2b2cd685215208144d599b7136626b40af85332cb2409c27f84f10a0226c444499ef1eba4c349af9685204e14044d589b3215226b40af853309fe26c4cf78f5d261a1ec4102939305ba451c0bd92e1364d4d7ed4c935f081e104c2029c1f356e3dbccec947128ca43a474a535f8f6222244d788552a7a6e1449e88f3249a4d7c7538605386543a6a9d939ea04f26cc85489ad02be5a1410285332cb24e4c6988b33259626accdb94d716923e94da594ff200e30645e69c0322c24374d3c92d9180a3b4cce496a51b5a409c4d78c4321d25fd45dc96cd289626c4670986333de34748639ca121824c446cd941d25da4b9c8c48ccca5cf431ccc78d3133e23ed469c97ff217e4bd4a2392e7268e5c54962945f20066574b8b5027ad0a42a410289ab136626b40af82dd204e26c4cf787b106ea3d74847930d08ae451ca86901d25c35b44a445659ad0a08144d599b7135a26cc442881f336a596427f84f10a024b844d7920f13625894cf787b127ae51741fc840f0aae6e5c42e886333961b443699ac72e2650dcb6987170f025a8cccc999d24896b1e4d589b12d0a207cb12974b0f6266d48548205136626b40af8533358e5bd4921818111ea134cc0183c327a1490e4d696852dea3efc4d599b71362207cb1289b302be66d42999ac7267222143d8885d364e43948cf98bd2a766664300924336725284b5198f0acb326accda881f110a26ccb4285332cb226bc90789b106ea5894cf787b127ae2174a4292b510c65174ce586d10da67024b4282050a3e6ea44d689b31cea5c4ca44845f39fe134cb689be3344939d6b4289b308ae42a4102851f375226acb12974b135a057c2999ac7267239d44d699d9030239fca499851007e))))) (q (q (q (ReplayFast.packedGroup 6 0x26aca2f8fbd337a467c9f95001b412301460c8b3317723ff49ff90dd2002672496592cd25d269e4bdb97f51e1a680cbc192d92a3e730cb398f9d26364c4498a5b8d935621a4b4287b12d2647a47cf90d8b42708144d58869135a5a143d88fcb1faa582ce3883792da242b429a809f323d413e0a9904f326a081c8115a59979a700ae47cb33179a4f1a887d10f37c6236cdfe5747ae8e1b4c368931f391d6366a0c98d9211a366cd2c5315ad0a4c54d0952d79a62682486e8c19180a5a14e7a99f11a724b5cb399b8d2bc968264d696853412695c4d5873113626a8c48b87b111061e1cbcc96931fb647a4dd795eb34421accaf4946b25524ec445288a928016886d2b968531b626acd0489b12d261ec48f48e8f135a6a8c9049a2135a26104b259807110645e4ce08fdb2a76245c3988f2d243640aca8782e923a2057c2999c2d249e673c20799fab44326acb429a0913625a4cd2b87b123d23a3c4d69aa32412486cc6d9a2134ae26acd0487311e5a5a144d89a8d135a6a8c7ed87b111065a4c8f495eb1d1e60fcb25980722f26704904953b31b60dd4be19a572d0a70f4c6d57c3a49e1af4be197d927aa60f47c19bcd381263c2958cc191772512c9585c3d935a0b740af9c3d2a1d695ed0491ef13593ef6788945f1f7a3e0cb6d585b99c226c4c2d9a5d34ae513ac30cce11362644cc305a0993626824bd096df2d0a45a479f89af1112592cb059807135a475cb638854a3af26bc171856501a6475ce6b93fb0442537ad04c7b113615e864d896df135621a4b4291691e7e592cc1498072f413cfeb4296df1e7e45a2e73daab321a739a79fc9af1e7e1594d045923a5963e94da5944b324568264d6817b34113cfeb4289ab2dbe26c44449979122e26b479f96852dbe26b44d7817b36a626c43d89a0520e65b1cbbc4f3fa07a26bc2a19a2ea07b26bcd1798750a6261bad04d685136222243d889ad10aa3e5cb63960ab6a75a144d596df135a26c4444997936a6245c8ce89ad36a626bc2a19a08b6a726c4b4296df374668144d7841b06ea255cda9519d935e15948ce903ca01b403487e4f2d92025a144d5886d0f4e26c4ce087c10f921fe47968f3eadbf5b7c4d589ad34465a14c6d8fc1135e05ec4d593f7043221b416e968508360df4a8182cf301e4f944809375149a3cfc8aa87cf36ad5b7eb4289b12dbe1ec4de356dfad0a688c4d887b133826a8ca9d888319c2636c66689af135a0b746228b3325962ee4a25817b1ffa5b7c8b6995f2a3e5f3ccf185650ab26544b2a8d5b2e9a34745e691e5258673eca27950f2c3d678e4d789ad05ba688cb42991531b5587e6d5968513621ec4ce089173546366c880961f1e2e57accf194e72981543e16e817b23ca5dac10c968502be543ce8490d3377e453c99c846b244d4b8eb2696733129688ed119685396a26c29f2c9ab10da5a149fb93e4b447688cb4289b10f626f1ad11da231ab6311459992cb17723ff4b6f995f135a512c66689ab25c6311459992cb17723ff4b6f995f199a3384be79a231ab626b44d782190a6a3fb4b399aab2ffe2f3496157ff99c2512c62289af39f6513c83d98b32ffd3fb64d782190a6a3334d118fed31f6027cc8b8375188a2ccc9658bb91ffa5b7ccaf8ce12f9e26c43d89685122e356c8b6951f218e34c44d597e127d24bacd6b9a5d1a3a517cda490490c526c029f4c9ad135e08649f48dab2b825a12971cbcd258673ec97196733556712cc7b8d1ca5c726c467092e3013e5a146ad89af135a0b74b1683792e5236ac0af853d230611fcc9d979b022a741ab94cc4516664b2c5dc8ffd2dbe657c67097cf218e34c48b6951f135a512cb428bcd258673eca27985b25d66b9a971cc4516664b2c5dc8ffd2dbe657cbe790c71a6245b4a8f89ad28965a144da8bcd258673eca27985b1ab64bac60c89ab1692535ccf792b11a3a67c469c963f2bc95ffebf597acab83366c88095c12ffe6364971972921193fb6c8b8d5b1fda54fc4d84fed9a3a311459992cb17723ff4b6f995f19c25f3c8638d3122da547c4d6944b1356535c5a48fed289e616c97589af2ed614d410c968505ba366c88095c131b24234b9492e32ffe6bfc6d5963f02be53d469c9027316609e4c8685592e59645e4d6968513621ec448b88f9135e05ec4d5907333de5b1ad09d7e51b364404d099916b447399c4d65c9bb5563ed29afc9b113563c64cf78d1ca2f3106c2169178b9cf59cc69c8f9d39cd57966cd91012b826bfcaf258f7936a63dcae95ce7ac7e739ac8bd2e32632645a769d97f25ea4be484692c722024b8a786dcf533e16966d7f9a58a5e34404b669a1721825074b398f9d25e24be484692c725c665fcb1f8d39321a73d4c898ccd19c624047865ae79b364404c4ad7ff2b825792a24cf191a716e36b1f9b8d28926254d739310a153640478ccce11e31579697c92e32bc947ce98c8dc0ad0b26ccb4291f321513fb67fa8c191f4a73ec7f68c4523de2f2ac30d07b34ae6182a60d07b321a730cd0194c0a5cb431c9725ab58d366ad2854c9b32d0a42a44d68ed326be726c8f789af0432688cb2c89ab2d0a42a4e4d89ad1da647bc4d789b11eba1ec444489b304320b74d6c950f26be552c8c689ad135e0b748109c2d2ee654347348e6328a647eab2cc9af0aca5962e4dced3135626cc85489ad02be) (q (ReplayFast.packedGroup 6 0x147c7ae966520e54036c3a900d30dd684e4d89a132e8e26d428f98ab135a40041749685122e1ec4441964b2c161e1c1ba9b8d2d2647a4c0396d1221e3a3c8bc9664b42726c4ba389b5135e40044d682e9322a399cc55817b2d0a1ec4b059a132d8e6f7aba3c9b12d0a62ac40f89ad20025d347339747135a61047b482e908360dc4c2e809f261a596c7cd9935077e4da4cec9827381d62aeb4298ab13624bc4d0489ad2fae26d480099311ab659ccd558bb921ba2ccc9658c05259a4ba460c9c8f27fe69e41748205276e14d4b1c97ad2d0a72d46668ce12f9e41ec9999b50afaf5a14beb9ba313615f5e4d88bb93412437459992cb180a4b349748c19391e4ffcd3c92f1200226b4b4289ab122e1ec4b059cb51fb2333499996d133925f5cd3a8f07318240043d896851e0e5a4c8f4905f1f8626b448b960b1fb25b44beb809f06e24d7cb4987b123d2417c0ff9885361e481a9afcc4316662ee460c9a09180a4ccc86e97f52d0a72d466692cb259a4ba4e4793ff34f26724d3a92f126be6184e4d58c19ab66304b398d1d39426aaa783da09135a4004b4289170f62582c7ec96d12fae301460c9c8f27fe43745998bb92666672496592cd25d269e4bc192d9396a3334a8f89af1cce62cc78352f1ad0a4bc4c55dba313614bc64d892f1136a682428f89ad20020ba410293b737525eb4c558d5b16664b2c60292cd25d25e0c86e8c1917723ff49ff9a7925b261746d590c71a625a14e5a8ccd2a3e3384be79a5d25d65702978c9b13156356c59992cb3412301496692e92f06437460c8bb91ffa4ffcd3c92d9135a4004c2e8dab2d0a245c3d8960b396a3f64b688ccd2666547cce49a7530b64bacbeb9ae69e0f356c4d6900130ba36ac8638d3121ba5a144d589af188a07fcbfa8f0725e2574c68e57d7813e617417482050a6a0dd4beb99bd323e3e6c1ea95b51f8562ae80089ad31564fcc4d858abb26226d29f9d3f3135a6824733837116664b2c60292cd25d25e0c86e8c1917723ff49ff9a7925b24004b4287b12c1672d4b4991e91fb25b44666933320be62aca8f99c934ea616c7ce9aab2f6e34744aa988135bd4fce4d889ad06e24004c2e8dab2d0a1ec4b058fd92da26b9cc55c2050a6a62aa800d68520026e8c4d85001a0024fcc4d85001b412301460c8b33169226aca6b8fa527fe437480089b534b27104ce499b5199a4b2c96692e934f25a148968d1d2f6e4b5c4d6954720025a14cd896212d0654944d85547988a399cbfa8d5b1e1a551a9f9c9ad28962ee496b9a09180a30645998b491356535c7d293ff21ba40044da9a593882672496592cd25d269e4b429cb533de33345e68d1d2fc65edc7869c9aa5af5a1496b9ba313614b5ed0490dd16664b2c60292cd25d230645a489ab29ae3e949ff9a792f064b6480089b534b27104ce496a5135a5a145dc944b25ae4fcccda912d199a34745e69a752f6e5f8ce7a8f0d22894fce9f992d6a28b4b94d018f9ca7e7682486e8b332596301496692e918322d244d594d71f4a4ffcd3c978325b240044da9a5938826724b52968513623384e5a99ef347e333468e985b2f6e6aac7ce585b9a62431cc2d52d7a0025a1496b93f333625884b419525136163064da98c130314fce8638d3125ae26b4a258bb93412301460c8b33169226aca6b8fa527fe437480089b534b27104ce4968513621ec47ae960b2d2647a4cf78fd938fe5b449f98bcd20be3474d3597e31e3234e485f931130c6310c0ff82dd310a451490352d7a00226d44d68e6725ae5d344d852d7b412437459992cb180a4b349748c19169226aca6b8fa527fe69e480089b534b27104ce48c452fea5b344d68e671ab62ee4b4289b130c272d4cf78ccd1a3a2f3496b5313a626680c9795001ad0a26c43d89001309a41f486191e91d1d430e4d8907d218626ba83ecce13412437459992cb180a4b349748c19169226aca6b8fa527fe69e4b4290012de267245e689b1354616bc44487b1122e5e0cca9851f040a26b4880837d20fa6a34dc698ed11f2660c5dc8d1d199a134cc03944b2b866ea4bdb944f26d65f8c6218eed3986439ccf893133406691c7ce98d913625a14d048889200241f4d469b8d06fa106c28f89ad122e660cc0387b111f2134c9b59493135661348f49aed10c657ac1029ba92b8623fcc4890b331da3a04ce58717210e6664c9f93d529427094c789a9929bd6366c6c9c6b1e223ef283ece67135940064d89a091356535c5a490dd18325a146028b331a62431c8009a09135a081429a97eb06ea431c69889b10f625a1448b8b3325963014bc192cd25d2437460c8b491356535c7d293ff34f2654c670851f2202106c7339a8d371a63b447c99832d262ee486f8d1d261a33342699807179a512c99c9a3f289e5edcc2d936b30ee5f8c93d9aab337a5b6cd45936d33e2011416e8f8301163ed469c907d205e310ce118f9d109244c498893b1217e421cc6c50019ab6430c4d78c43351a6e34c768bb91a3a3334cd29000a18722243d8851f040a26b4b4290c30f625a1448b89ad135667bc83988f323565de2861d0c338e2592cb0598292357601cb635525936a25d4a92891723d223e4e0a9c0b20ee46ac452958c9e0f0ba4788945f1e0e5eb48a298c31f02578ac98c2050a6a64c486291411d96473a887c205221d4fceaf296849f7b) (ReplayFast.packedGroup 6 0x2224cb598072ec66234b079259277254ec10390a126f5590e4d59a132c8662cc4d65939b8767336d049b9f135d6b5672e8e55040a6b529bec9ab1cba3964d09937d3166052c99c9cccb5ab0ba429a809f35a9400699e95f2b8775a14e1d9ba3136170eed099685387640044da9557105620a47f49c8d13616f560439b9737aa64e2800da132d0a4004e1d98e1135626c448b87b106ea60fcc76956b34e6670420d91492cc940064d69c3b200226c496dc37528965a14d049a1331c22ccc9658c05259a2ee47fe94452f06245c3d89693391a63b48f49a73179a601c666936b25864b6ca6a9b9b2a3e69d4b429c8d300e245c3d89a7326d6629482d9746b4eb4264d3a985b1e224124b42979911fe1ec48f49c8d2d26245c4d59a1310d24d747cf922b10ba3fa4a6297a3110e21ec2e991f9249e0284857946735013c4668e96db37223c44e22830f1b5646e46ad97bb19c2739e8638d31289e712ce735649841a147cdcb96492e6570ee4d89a09135e4004b4287b138763f0c4d6817b2c16592ce5a84d32da25a8428f820d314a0dd4dcb9bdf1ee610b4ded56a1a0025a144da9b0b2e9a5a847d54fc3b87640044d69543935e05ecb42960b2da241248bb87b13426550c21e8fc3086a48ac1bc842d2d8e6e449b489b5226a148c292897722e65bbc7bb99251edd550ed0489af02f65a14b0596d12092550c6ad9cb5199a431c68e8d31180a2ccc96592cd188a2ee47fe944525a26b5c670944b32be684c76989af02f65a14b0596d12092550c1719c7132293b4e4da8977179a4b0cd2f9c4b289e6aacb398f9d1da62ccc9659a09180a4b345dc8ffd288a3114caf8d1d28962f349619a5f38966aac8638d3125a26b5c6ad96731f3a3384b429cb5199a513caf2963f1a726434bd697af06f258b2769cdab30d23b4ca73990eb8774004752da132d7e26bc4d682e3314a05ece389914b4bf5354e7c505bad0a26ac3d8969323d265ca927c9af0e861cb492756a1ad0a684c80080d305765a84412882706f225dc48b9cb520b61b2cd2f8ea5387650fc949505b82f60b8cc2082bb01a6106c82d8207286670d41869bd52d6e402cc789c852c0e6412b50d4dd2d42416a800da13200217b4b428983135662844da9c93135e0aecb6e88853616207c10396b1240a6bf442e95032d7162864d89001135a62847ca83750a3e5a1420d979921be72327cad56b1f2a26ba86fd6653293601cb685001ad0a4004dd189b0a00340046d599491f4b6824d0996bf218e5a144da9b831a3a26ac59994d7169230145dc91c91a624b2c9668fa5288a5e0c4d889ad396a582c7ae817b21be3334b689b9b1b36712c96d951f21826aac976948d135a69acca38f72a91b356ca469673188a5794cfe90a8b29340046d599492f7e26acd099685136226b448b87b132b626b4298820d02f671c4848595bb2b660a4e46837534e610b4c03936b0a3e61d2e38c9b10f6222244d6968538e260a4b63960aaf7f65244d59685136226b4e3f87b133de60a4b0589af1fb25b1aca4c38734265a144d589b1135a245c3d888f93306601cb68994932b6147c20d9664a0ef26d4d0985ed2d0a26c4c268787111e5d3483b83712f7e106c1ed96b72d463dc4a3d907f330a5c3a800d00134265a14a3589b53926633ca3589b5342640042f69685135626bc15d96dd110a6c2c40f82072d623ebcd7e950310b9633ec679b0ab92726d4d0985ed2d0a26ac3a498912aae697c3659c93104e20944a68ea523b65b52a81c9ad10c605eca81919f0c7e192c808978ca87f229ca1f546ba00251ac8d5956b136146ae800946b135e3e544d8556bad0a245cab54f9593563e54b4298292c16592c8d589aca8d726c4800837d0a3e26acd0985ed2d0a260c48b946b111e26b4ae1900d24c61d24e33983d2dae54ec3278f852d0a245c20d9c172cca4ce401f92170f626352931c9ad24c64672806c41b2b8626acd0989ad06fa147cb42900d0e921b2ce33915328fa4d0ca9d8f0b3532668c3d8942f383140364d59a13135a5a1448b8983135e1594931900cab8760fc4d558a193563e54d099685136226b4c2698a12b86415a800d6852002240cb0589b0b2eb356c59989ab29ae2d24d048c052392431c69892cb259a3e94a2296852f0665d4bc992d92d4a712cd6b9aab2ce63e74d735001a002347459989ab29ae2d24d048c05177247248639187136a34c496592cd1f4a5114b4291012f0626c4dcd995335ae443c8c39b8d2002366c4d89a092d0a72d466683710836347469890c716664b2c6029783259a2d244d594d71f4a51145dc91c93736654cd6b8ce13426712ca279aab25da6b9c7da990d1f4e517cc709664a21f71fc85b8c45199a437ccfe9bcf1e326aac6cd8fb525da6252dc6c9ab1666535c5a49a0921bd40068c396bf342540f64d789ab34262224cbc87b12d0a245ccf79c71345e150c81e89acae670834b995187ad0a26c48c389032c1540364d7817b201962ae2a189772121461e4d689b134265a144d5960b2c960dd4269980726d66524cad8ea38a3e3d74c3ad30d2db56526b4289b12c96601cb0588ff1356684c44499790f624f5c1ba96dd122e26b4106974733de619c9ae9c711f2e205cb919a63080e6454ca49875233e3a8cc378fbf0a8625b41e29479230d5d1e4d887b106ea5a14b0589ad2d8e))) (q (ReplayFast.packedGroup 6 0x4584d0981ff1faa5f546ad8d1d179a0b740c989ab216e4ac46668d9b1a622ccc96795cd25d23114caf9953218e6b5cb26985d1b564f1c6708fb32d0a2ee4a25904d258673ec0809c4b289e675cd5597ad1d455bc6bd696230246675a751d673321a3a8a7eada131f6626d48b089ad03fe5f544d58869102a3f52958d6851f6646944da5161a1ba2ccc4d594d7135a2d2460c8bcd3806458495891ef180a5bc4ce495cd25d269e47d9935d1a3a712cd5592cf32a63384d1f985b218e5a146989a131b364bb48ac85671ab659ccd468bb92112512cb1f97e3289145664d681ff308e684a9aec9b52d0a26ac40a895526ba4562958d6851f6626d4d0992b130c2159c8d25861b42626b40ff9846a34b222448b87b12c5a54544149b02a563366c5998bcd259e573497490dd1356535c4d68b491832700c8b09a7932a6338462297ab347e616c86382dd03fe684c0c98fb3136a34c49588e67209a4694c308d5b2c8e6aacb268d1d2ce63c64c809088a2b34564b08590b936a25dcc8594552aa153b64da935d29d953be8bb9a132d2a53ba844da13135642242a885670aba0b740ff84cb39d23eccb429a491b5653d48a3977b09766f62a23cd9b288d6bfe16e9a1302fe3eccb428d9b34924404d7f8dab313e1364d5d93192302625a751cd392c7e6926cbf8d9b220269227d9da131f6655ece8a4fb3840a26c47d989ad2d0a3a8cd0999db08b61174d4695e6b3b73ecc4d699db311e3a8c9389685311e3ecc4d68ea3351a6532938d6850f76684c19b833b066a147c9389079351a147c93895f32d0a62acd0989af282e064c17197fb2d5e245c15f923d06ea147c4d59b0320c643b4a698f7f372148f6d098f9b247a7204e79594d8a3e0dd428a852f329a684c4d794690326033cc5a96af057e44a426084d52f663eb2894c3750a3e684c26191292f673ec421a84252f664c34bc24fb3936226b4d098ea31f6647bcc4799db06ea147cdcb932d2d0a245c22898ab212249748689d152d0a1e0cd09845b08ba664c8e789ab1f6605fc26583750a3e1b2c76a84fb2c2e56a49ec83d51faa61dc4159b2aa1233a8c4d69a13265a623c1ba851f1f6647bcdcb966f1f364244d09932d311e11744d68ea308b6473c255968531de3e6cd09817f39d20dd428f95850f620794dc89c832f760204d135091a12263d429784ab342605fcac29661316e4ce2996c9ad0a3e49c499699dab16f1094986588f9362623cced9685316e68d44d589ad26ba21a47519a130f62245c1ba90bd311a147cc55927130d2116c22e84b72ca63dd4d84978f308a3e5cccb887b106220b47f4962711f61cb4cea9ad329f9594ed0984ab096e117422d968502fe132cd1a89ab06ea63d485e935d10d2594ca62924f32e66104ba59199266a47ac88a84172b8e3de4b77808b2e4a6c8478f5973ad0a245c3d889ab26ba21a4bc78f97332e65cc43d8fe90d06496ac47cea3135a0b8cd0998b733b65a14d1a988f204a032c88a9a44b16f26b47519a13135e51a4c5b80cf019644544d587b12ba669127cbc7b1110e3e5a751cea3135a676cb1d89b0af0b5584bfd9784ac77684c4d5963b03265a14b6e88890f62245c1ba9b9d311a457422d845d095662acc3498ad22621d1c832954f2cd654ecd5090d127b241ca8aec9ab111265e48ae9685122e1ec4b6e963b27e225dce6c98ad30de417c3a3906310ba6c0c9ec90b89d4726b4ced8ea33a2a684a751c9b1265b684c2659ce9135667bc1ba932d22463a8acedd9db135e26b4c5485352fd6641cb429a8d136166b68cf99acb20f26bc8f799071eba26c2c83da1302fe132ce7483750a3e4c34a499339320e3d6ac54da133a2a26c4cf789aab3b7684c4d6984785ba4694c2399daa59f4b3cae6d3c72b996c860a69b20b427684cc5489b52d0a64e4d8586cd2d7e41dac9cd8a9136a684cc9c87bb2d0a723caab882b1052702c4d85c8f935a26bc0bd8c45135e26b4c5489b5391e6824d0996bf1a3a5a144bb99390f76301459989ab1362245cde3960b177262ccb688bcd0576512c96195432092697c7d288891eba36acc569369233e65d4207989ab15364e4b4289ad3152060492592dab15362a4b4299390f765dac4d789ad0a3e416c81e89b1110655ac1ba960b23d245e4b689ad52cc94b6ebb589af20b655ac4d858a993565dac4d7905b32721eecb4288693152492cdef576bad0a5dacc9c87bb378e26c2bb5d76b34124b6c106851f34265a1482d8983207a64e43dd89b1135a6a8c48b88830f0e0b8cc59817b314a54ecab5922d322a033c2ac965506ea6f7cb05964b374e592440e842d2da266ec7b99a9921a63b24ab052db9356416cc1f89b0a0b740f4d0989ab20b626bcb1d89ad13626b5496d505bb4120aec82d820d0a3e40f4b4289b1135a05ecdd1983925b6550a82dd03d136226b4c52905b1d4940f64d889ad06ea147cb42903d399a5d8ce46980730e9733681e89ad06ea147c4d79ccd02f661d6b42960b1eba5b44c3a503db2721eecb4289ab10d240f48f49693399564e6d04993934265a14e1d9b9f370562a6d099685135662a4b0c5939b87664e4d6adad5135964e6e1d8f83327226acd0996432c76052c72c8e5d135a4ce49be996aaec73e0c4d59a132c8658ec0a58e591cba26b499c937d32d7684c3a489ab2d0a26c448b87b1391a) (q (ReplayFast.packedGroup 6 0x10416594a50e9265bc211893112f2594452d854321d647d49a199e52eaa6b44b9e99a13082627480b59e592ee26ccb429a9900820b2cdea94a50e9265bc21189312ca226c4cf294df00fa653acf2d3f512ee5a14dea94a50d42296c3a4934313624f5c4d99a99008265bc4989651127625cc4b499e50c16502c308860731962204d9c90d70c7a3df4050953b352662ea940c2bd1c8e4a0403e991cb94b26fcb7784cf24f565b60a591e0b29f6a4cc8ec0a1323967964bb968500826f54cb78423220d65be4bb968537aa108c49889792ca224ec4d98a5b0a8603249e780c3018e26bc3a4996f33ca26b49df82cf00826a64c0393dd329e537c7be831932da729418892d3202e686cc41933901164a129fadbd512ee26cc9fa89acb7ab24ec4d8888910a13a7ec038e9eb84b0324de1589181120b442928258b1b726b4c6d93f53425636e4d689b113564584c1f98daae6f706cb9b58db935e636cc4889b134265a14e2c851f06fa106c19b916113567094d469d0111b673a4265984137b66f54df18f72b123636c4d891612d0a26bcc48897513564994e299c25307a1d14b4288d511a645844d5881f241e1ec49ec9886b1b77454d095c59a2c25a14e2c98db3426158c4d79161135666ccd0998db0ac2158c4d8916111065a144d58e87309a5832c6dd1612d0a636c4d69a1337920aec10694c91f9e4582de4c9af135a4584de4882135456f26de489ad354626bade4d161103a26bcb4289ab309a3fa4de45aa393624584d09968513566a8cb1293f524116d963ce886136c94fe69fc89acb45b0104d1654bf90ca207ca5f52c7a58e511c9a353139a3a643498952e3b42e4b8ae02dc050c2641ca991c33b08565744816807f01fa046cbd3978aa35302748d4529da05a4762971d2e5321a680c97159019a62431cc804fb380820b04b4a842b03260224d1b8fb3253a03f4327954f2a764c8c7b797a728666f44cd692a49f6768dc88b9106b67f6cfc7b7516193624584b428fb337065a148b089af351a722c6ad89ad220261746d58b3325964584abb8c05259a4ba4bc18c4332be4b6486e8c1917723ff49ff97ab2d4a34c49ae8d1d218e6b5c99997f52d9a7284a0e96731f3a356c8638d1d1f6634c4b428f191a7258fcd245c8b935a4404174935d342673a420d984134d6722c10393b7387241247b9815926d23f22e45c9ad220261049ae9a1324ae106c1b8932b02fe73a42658fb3136a722c89181e5058a3ec2e45c41b06e259948249c8b2b3d440659992cb13563ecc8b09577180a4b3497497831886657c96c90dd18322ee47fe93ff2f565a94698935d1a3a431cd6b89ad28965a148808b492fa6535ccbd96cd39425074786935d218e34c48b08c4316664b2c4d58fb3136a55dc60292cd25d2657c86e8c1917723ff49ff97ab1a3a26b4a2597d332f65b34e50941d29ae2d24bc192d92d4a6b5cd09817f39d2132cb4289af26560dc420d925734d6442c6cd92ed24d63e0c89181e538ee0b1401c8fb1040e1b4c9db919f179a663c9e886d10da65ff444480a12766435c2d89131210e417c9d853d1a7a214f42958dab2c46643469c8fb5349242fc98899a5199a6c5cd3e526bb42626b4e74935d083669ac885837111125a147d989b5135645844d7966520923dcc89a89e32d6e3e0404b926b06224d9cd0984cb300a089c115835126754d9ebf585430a7a408cc3e86d10da6213cdbf85b10c7a467c38b9367384e73c2786cd5b216e59cc6668f9d1e1a34e4b1f9419334a5fbaa0cd4192fca4b2484692c7232a366c8f94fb1859e054cd09936d23624edc26a8201044e3ec4ab0535d9f6645849ae89aeafab6f8c7b95161935a0b74b428fb3136a45844bb9a13032626acbea86cb1daa40ecaab8951105620a4e01873727164e9c759905f2ffa1c9cc0f8f130e861bb4868910524a1700e7d989b52faa684cb42916112ee700c365920d2aae20acdd0982f13564cdc4d691ef03fe064ce7498b309960aeca779ba91ee66e44e4198691f0a0c3c0459073226258143dd97fd308605343418715242548364da881524195f56b428fb3136a4584bea89170f62736448188fb0d3e642abeada13380626b40ff97d51ab6366c7d991612d7e34746988c4516662f34ae693c72d0a45a4602944525a2431cd6b964d32be26d44bb8ce113562ee4c59944b29de4b0ca6a9cf91b5661a4e2594e7355659ccd24963f1a7245bcc865c03935a0b74b428fb3136a45844bb9a13032626ace0186cb0e926ab481d8889346a44d4aab982f32f220ac414977d39d262ccb6d8f851eea61a429e9835062e44cae01d0c716662d244d689ab29ae2f34e0199231b365a148b092cf19c23ecc4da8c4532be654c8b494ed1e563474d1f985b38966aac9769aff1cce26b2d7fcd5b216e59cc6669b9f35fe67f48d28bb8b5ff26b46708fb31a625a1478c8d392c7e6924d7f8dab2622651ce4e590ba0be642c3729532a9db26d44aa968512ee205481d94ed0dc61b9c2d89614a2c326b48b0985d1b565a14d098fd5209a4cdc6ad8d9b1a3a34c45998bcd259e573497490dd18324f1c8f78c0527fe69e4ca990c735ae59344d581ff2bba3ecc8f1956519c242dc66697cf39f61544b7892b1342e2ee4d5593332ce66724c885cfb935a07fcc239a12b2236444d24504d9f664d727eac9ad2aca) (ReplayFast.packedGroup 6 0x710c73d890322c61a9c34b8089135a05ec15e89791366150c064841f346e0c44458917f32de1eec7a088891ef20104a5b830d2cd2575c3279a90b2df150c4bc8977136655544d69c43120648b473d9685019245fc1b8808932de716c7d7841f2e1e0f5452d9365346e0c44e0b89732dce4f5ca44978d2d0a00ec01a9cbb1ee55e36e68978d11122174aa7860d0fca5274afc9412a2ef1ec44448850b9775a149fc82bd2a9272ec7639432b8b7710c73d890322c61a5ce2d517f8f6252248bf522db2de5afae21c9772d0a1ec4cb79c43226a24bcb5f922d1112523ce0b8850a45b25dcb4295550a8625e44d687b1245a45dce219135125e635c911814b2b96134cae85223ad0a4fe4104820b011205ec15e89b32b22488ca9c948926723dcc7c681551d6a00d4b729224aa734fe404482bd04a60f64a9c8e8d302e00d4a4780fcb88725dcb429555245a26b48bb8a5b32de39ec2a196bf1f5e10acb42817b38866f9c3d8943902f610ace2180891e660f649a2942509a66c7cc5990489e670af4c1083ad06223b1c11594332b223ddc8b188ad1e666c52a1cd685011226cc8b19489363e50e4e558311115a3ccc82f8f77061a50caa1cd68513664ce47b9814b02aa3e34a1c943cb7cf134ccca804124f608acdb65b1f82f60af49119b1f04566f9a8bbc9772d0a296ccb796bf306548b64bb8a5b32de5a14b5f983332de25dcaaa89ad2d7e05ecb4282bd245a030406298d706f210ac8bb84d3332a61cc0a495cb1ede0c34e55517792ee55544d689b3328e25dc4d987b12aaa26b4a4493392ae560ce215830f261a60cce21522daaaa26b4c5989772aaa26b44d9922d0a86296c4bc897713665a14cb795551cf626b48bb888927f202243d893d702f60af44b9896909a623fccca80412b960534c7383d9085652dc07e94791d2e04a47458e912eea553cc48913526ca148c2d89c43105220ace52941f25123bd4b91522db28e57464bb9555135a26cc3d89489267255ca8bbc17b057a45dc2699873008210acae895caa2ef0b8c8bb922d0f6205ec15e916329123984ade86a33236460482f9bff2e066cfcae856c39c9e1d249405223807607a47c65a37883e54aac6fd8df1ee139ee4bb9685008225dc4d996852aaa062473d9a3724465b0c9d7888939a2022415e841f2cd2193cb809695066e553c31f953b01424754aeb56c392ee5a1491187b1346e5b0caaa82bd32de26ccb5f80892a2a488c85b94b6aa2b0104a5b842b01fa54542158041264670dc81455159112545483988510c2a5b52911da372aaa25dcb4289b32d2a445ad1bd55512ee26ccd1b89acb67f00ec01a9049367d55d69fc82092ae939eeaaa89772d0a26ccb4a8e7b222e68dc4d64e7b92ee5a1421595550a865b0c25d84b1094e12d42b380411cf6488c3d882bd13666d54ae88889216e41cca8a88510c2a5b5641496d51f6626b273dd55512ee5a1402084a70976159c0c489b301125a542158e7b2b9271ec85b94b6b8f7129cb4289b331ae445c14b882910563dec9949c7b274939ee15e8e7d1cf6573c88b80fca4475a144d98f73062e488c7708edd08560d7ab61c9772d0a55540a58189057a26ccb61820b1d5a1294b3f803530953ab6756815513593ab64bb96852aaa4fe40a58089057a150c4d996c304163ab4129913503125644bcf996f14b6580424e88b30ce23adc4bb89b309b226b275bd43928663ddcd8a5601ac0226b2756d6850296062415e89b31d5a3adc75d9061039200d4b3f9534ad8725dcb42955527f2052c0c482bd2d863ab475b8ebb20c201040e45535ac0226b2830c4a509464182bcfc9772d0a55549fc814b03120af42a1979f2d865a140a58189057a26cca9a8ea91d56129425181c72e7200d4b725535ad0a082c0a58189057a26cca9a81892d0a0af425284a328724884c099432aa6b54d40e2967f28663ae47d056e5863250cabcfd79f1d5a3aec25284a3244171a62a89c68a95f07fca575a97b52e5eaaaa6da192a994ebe1b8841f0ace4ebc1a0833f2dca26b2ccac2cb3329555652d9555254326bc3a49b85254155564bb9685135a555416589791366150c044841f06e2544c05f843933f2521cbd79991203e052ce4c9b89300e66548b15513aaaa296c4d789ad0e9243ac4bc89772d0a26cc4b485432a264782ccac4d300824ceadc4d685135a0b2c4d99b892b225222a89c041135e4d0c95082cb268a071c93d814b0292132c82495130f621a8c3509995241e18549eb905f310d544e01d841f01120b2ce6895ef207e4d2c203951321ad47864bb96850112107c1b88a5b135e1d24950996f2e1e56f2aaaca5b371551c61a0819728e148be917955523c140fe01d903ea53b0b2c02084cb2652554c94e927ab2df65bc3d889b0a977134c0208ed9237652ec1ab996d267565becb793f512ee5a14dea8423126259444d8893b136625cc4b489ad294a6a6415e93d7237662ccc52804102f65a1c87e845709ea4a04b609927111254ecb3290d92a9e5844819865d297543f62b290fcb53325dcb429bd5135a5294cb78423126259444d8874935320b2c02094df00fa5d54ca754dfa7ea26c44bb89b32d0a6f54498965132de13fc22c8ef3300e4f5c211893b12e625a4a6f96c1275e222487590d92a763d5caa75a99935a296cdc59bd512ee5a14ba589b33532)))) (q (q (ReplayFast.packedGroup 6 0x5f741399531335d6a2e8478371380a107caa6808905966e2c88f9a8b136251fc997913d37424d94d4b882910563dccd3e95baa6b70f5c1d6511383d20b2c262911326b65cbca28523b883e10cc1e9812f06ce48eadc5c371371651fce02932f227a26c4444908f0112495c20f932b2d3e081c89798051efa60ecaa68a0f040e0b2c044817f268a0f5c1e990490296054c1299135249213547d6935b2422413c0508ec2a493054c0a583d307ae05fc7fc92491df2615ccd7583b875a4d944159a7ca11f5534e02932b38125a7c847983b36ba26c2c1dd257380a107c044983b300a132cc0183a532516daedb59a3ca11f7014add9b5d13616cf604f82e92a9a0b2c044910b367a3dcc0a5904f226a094adc5d54d380a6e2c044851f05961584a3f908f08b64eeadc5db8b380a728c20f8371099669ac04486cb38b66e8482f9bbd268a68f6165817f224668f2dc5dc0501121b2ce2d9b8b0192481c414882b2efa72cae51c815394551fe1b89c050682031ca3f947126ae54eca419a67279252fcaa790eb0c0e57baa5fdc052a9a0b2c10285352fd652fcb5395bb34ee5f72d33dc0528fe0d049ab94832a7626c406380351eee5534165817f34ce7014063947106e2052cd28981b38b61b2cdd08089399d69460a59c051362031ca3883712d3e6944c02822b04526d74e675a51829670144d880c728e23ddc1b89641059669441fc84052f120224dae9bf72dfa4292bc4d5bb21496946995954d380a5a7c0a58341290626c40639471006a3ddc1b882cb02fe694485295bb01121e7420f9257223657bc8248edb2dde5e24bd8982124f60c44d195a67b4ce4d5ca41953b360e553ad33d69f2fba022420f95ef2e0e03f4d3397b13a0a44d4cf48641038e1b4481180a1039a64d2a5fc41f37dd6c1e20f9a67818e00d4165808934ce57ba852d54d1ee65ba4d4b97eb226a408c8529204ad4f6fc4b5356419362590410289b5380a5a7cc029641040e0814d8389b309b226d440f92070402080ce029d01011252fc20f95ef225e4054b3f92951d8a4d941d45641b81226c4b2085612af259042b0840b07f2104c72c89b1380a55344d984d902be39cc165817f2b76132c020933906ae07240a58f731ce24392739c9b5103e0b2c0449d01223e39cc7b98edb297e5bec990921ea97f52fc4da55798f0e70144da9b07103e706c36886d3210e55e49ea983aac833964e0282cb02fe59044d9970924ea59044d989b1380a51bc2289b31136a7404ce3546fac8226cc265946ea4eb56ec93a84cb08460104e2f933906ae07249ee814b245e6ad4a5959c780827342b20c9b10f623964e02964124ea671ce009a7d0d421a8c7bc99b124ce5674af79114ab3b671cd3e908f336149d6165817f24ea052cace5275ab7649d272cdc052a9a0b2c7298e591cb65ba489a9681380a52e41a093572a7651fc0af954d1ca6396c1658e592dd244d413b89b10a3e26d440f9ae530f2467ce159614ad0326cc28f9680a9737014aa68e531cb60b2c72c96e9226a52e40a489b1342a5cdcaa69c05059652e40a49a15103e394c72d8e592dd244d4a0d57379ede44f47be9736a837030ca0d9031240661e4d655681ad0226d2c3ece531cb2396cb745c05ad0a636c4da916112ea207ce02987d226a5dfce2c9b07040e6ea4c359621135626b40bf84cb066e26c4e0d9d012ffa421cbec93d506e226ac20d8355008a3e4cded8f7330ee3e0cdf65c059cce26b2c6dd3c931b55f7602095bb27f20b2c265969f02fe072499c94b9040a608ec0289b4b9472554e2d9ca2a21b26d48869126b6071ec448b9b02ad9f07fc2ae96cf215a608ae86c193011240b4e86830d222e5f72c36c2bd30da7014c6f59afadde66baccad41333295796af28daca7df66548b15537a01e54dacaad44b13593b6eb878edb22313bc629182591de20eb2e41cedb2a4d6d6e4a689b4b99f107ce675a2f903e26d282fc9b50d96449cb8f970ead03207cb40504b8a3e0dd41d6584781826db2ba8c9b5240a48041039a96b55f3f348b05a978a86716cbf55545aa9a30145a4954527fe6a5adacc42736b26abc91a59afa22666bac11c2bd30465d42db6c9ad36da08342b19846b6db6db4de1dbc3136154360bd89acb7874f243d89bc2b6db26b4d0993f90112147c4d89b6d31ae0de49c49cad222d6db6d0982bd0112147cdb683752712543416e904aa9d70eb4739963529d56db64d89b6d279254fc4d85b6db88e684c28f89ad0f620dd48dd88f509a601040bd9b6d24f5711ed0993f9057a711c9e489ad0f62065435186a11c92245c4d985312a7a417cd179b5b0536720c0249954b9070dd4044851f39053926d0980890a3e0dd447c96d13905728e365894aa79326b49e489ad342615941069846ad3b54ec026969d39462702d86c9b538b66c32893d127136961ae4da882b0da6481aaefd0dd18323014a6592cd25d2577a9d4c20903364ea44d68159096a61aa9d4c19b057a4ea44448e511c924fbcd9d89aca7534ea44d652d1a88a4b42893dc5b224d606e4da86cb38b62054903532989964ca2758ceb1303555369fc9c58b8b7716c4d84fa99f525514a22995f188a60ac5dc944b2a993e76e259aab2ce63c64c808f9d32fd577e7f995deb2ff65fc97a92f9258e4232e2ddc5b22ee25dcb429555245a296ce2d93652aea) (q (ReplayFast.packedGroup 6 0x108c44187b10d361a8435195eb300e07a442e99672da223e4a449cdb378a43948cf953b1cda62f4b0a8609385608e4afb574b8f6226b48cb815f08463b1c102803d1ca65d2ce0495ed08ae4f3cd66981512025b44a5d835733b260fc1ba921900fa3bc27e5cd5b1f962144b889bdf06ea347440e842d0a3e02247f48d9b2bea6a244d98dad17724b54d799cad2712548cd319acd302a2d24966891b135a2f34e608fff120223fcd0c95cb288a3334a6a90993736310cbe7944f379e654cc8692e525c6680cb268fc724da7184b705949936226b43d889172bea652447c529185966ea2d44c9b10f620dd4d4495f51365740e4d687b126c2740c8dd9a8d2e264a444d9815f378a12a41ab8e7d1ce253a2dd4c9b12d0a684c4d69a8d39d157d64d887b1122e57d447993c91f9557d64d889171d8e147c3d888f326c27004afa9a41375226c448b87b126c23b1ce0088f30a3e02242158e4b06ea3974dde9b9704264ed2dd4d161135a0dd43c39bdf39d210b41029ba9272e524c8d3902d37fa6f6c46d97d4a76b4ed494e5b9785960224aa49b971ee673a44d658dbb1b64582974d54d180a2d24a6592cd25d2657c60c9c4b179a5512c6eceff1e063c148c258dbb1b626ac43498dcb2cf0b2c0f49966a503061494e513d811244f44da4e4f9c9e03049404e5d9cba3b7a725ce4b1ca254da971d2e337e25302b61c0c12d8548661b59218b5df14d4d7789b4b7876f0c4d75b59b6b226aa8b9dc5b22e5580eaa69602a2fb716c8be50fba1f626ba9d1d3a3135552bea5789ae9db7022476d89b4abc30324af089b4a07f40fc4d5582383fe608ab38c5332ce159a615e9668b8b3716c8b9508786f2421ab2bd1192cad4f061ba9bf127814fe69fc9c589c9b44647265b9fa2326e7a9e7d3cf31b54e069fc9c58a10f0c4441796b6b9832f34aa69cc0a2334fe4e2c5a5ba7f271629e4dbf12791423e4da86a305966fc44809b0d211e72d4d2d89b32e26057c88c8207210e1c5c9c08f431f7e1f843f28f290a7a5fac912959b384161eec3d89b4a14b42944da5c5bb8b626d2c19d8331369739edf89ce6a4db6fc4936545da8ba26d2e81dd0313694fae9f589b4af235e444da4ef39de626d2ba6d74d13695846b0889b4ba0374044da5d15b7e27452d5edabd1369734ee6989b4ab0356044da5521aa4226d2d8bdb171369469edf891a6b6536ca44da5b5db6ba26d2b85d70b136947fedf891feac5f58bc4da5bb7b76e26d2969d2d313696e16dc289b4b5e76fc4d795abfb57e26d2af6dbf12bd95d4eba989b4ae1f5c3c4da54bda97a26d28f8d1f113695a46b4889b4a36b46d44da5035b7e240d28c2d185136949e6df89278a0df41bc4da5009905226d27e6cfcd13694a4694889b4b5bb20ac4da55f392e226d2800c933136953ae49c89b4b3df1b344da55838d9e26d2ce2c6d313695ba640a89b4afd325444da547f8da226d29e4c9b5279251fc4d7539788ba4e5a88cd713300e55341659bf1264e480489a8089083e5c1c89e814906e24cbce0b8edb1ee64ce487280491ede44648295aaf8106707407e5219a43226b2b1ada1311f223ccc0395909f1b4ce47c650fb85ba43eadf8c9b11d8e6fc4b1a820534260b2cd57851f2fd25ba44aa99e7029a6714020842b0112560ca9f99ef381257bc73b96cb31e15fa6df89a1308560b2c28f9aaf0112395cbf45aaf9d8e6fc4d0980890a3e0814aa45389a7120104e635635b7e2684c21582051d8e6fc4d0982cb06ea549c188851f0112720c1d689b12ace5524b1a814d1ee600ecd578901396a22b44d989352c5a7134a75934b2bde104c8005aaf9d8e6fc4d09851f06ea0224e4182cb2a920eb4b1a8f732a4e6abc4d887b1271257cc7639bf13426022428f83752712720c1659549075a58d47b9803b2ace0534ac1952706226abc4d887b127ae22249e493dd135e6b7407e8e791cda402426981a1115a23e47b189352e26246c42e8f792ac540267639bf134260dd4d0855f3ac5a24d44d695f32012134cb6895cb24fa4d0c7ec92a1233e72bad57dbf113621ec41ba8ec73426022428f8207127a24dca479527075a0b2c80484d3120258b4d08c0890a3e0b2caa4958339064e24dcb80411ee64f74d0880fcabe7684c8dd8903135e0af4804557bb3a6601c7245cc7ab8a731ad16dce93459720ee4183acb7e36904df8957b135e26c476389ad2be626cc1029aaf06f2205449a851f011210ac825952b377a0f54188973520926a34db55aafac5a26c2df8c9b137e26aba7bcc863281555eedb695f3136655ec8b08f79136241e4e0d8f713962245c7e8557baaf643c415e97bd135943c6878820d2ed226b2af9d57b08a20814af94ec7a7f27162767cf771d9d61eec3d9086b80b421c4da5a41a8fe6904e025119a26a446476393baa4af05249ee513d8596052cddb93652e0d5906b2089aca8ff59044d6535b81fa193c9185641a11e7452db5d339059605fcdb5508f86e27014044841f211e5904291935aac837014b2081e91cae394ca3f932f227a26c492b932b2476444cd469a3cac8326c4847964106e25534a3f9c05265e44f4165808924ae107cdc5911f1de24124b5b831135161b443699b7f2fba701420f954d01120b2c88f90492d6e4cbc0a4830d1edd5f76bfb97dd2dfa4a3abeed32b380a5534165817f04ba) (ReplayFast.packedGroup 6 0x10ac99d84d3099e134447a8e612912601cb14953d02be69ac1b88ff92b4a5adcba883112672662a99dd52f361645848dd82cb008226b4d4689b308564cec0a699dd201258a4e0297b91f36465e3d89a8d136626b4d8591612a5e10accee9add20123fa48cb8379261a5b4c8dd804105964cec0a5808911123a9c4d6804105964cec0a5993538b63bccdd09c172b9564d64d6853d26927024c9a9bbf06ae025caed4ea7b0525174753808938b63bccb179ba1304a1854dc94ea7b0ba14f49a499351d4e6b6aceed1bb135a0104165933b02966774d86853d2a7a7024997837131a60c34cec93dd26d64f0cd57822b2cc96a363d89b0b22c210ac48b9a8d0596721cd209b853482245ca9787b13616458421588fb2a7e54f41bc959136164584a9787b108566a3448b9a7311f656fcd20953f2a7a0de4abf8311261a60a444488ff0596010425f89ad2aa63face749a2d37ce6e447c0913531c271b473590a51e1216ac8b2915f275955fe98680412afe72ac25f992113595646ac88fd913595646d468041122e1ec4d39835705965644aa9927b23b26ef44d698e10a4a08acbf599d71dd66fe2e43dc872c6a5de4e0a91e9135a601c0a596292da26c34c3f913d34d671fc4da513da14a6f9c1b89b84ab7f6c2c8b0952f351a56fc48b87b134e60104215913d34825ba4b16513da27a02241bc930d2dfe0b2c0208335097e554c9949cc6adff5bfc89155bf85960524adf512381120b2ce639123135944f6d2d82cb008244f4e1b8335097e4ca4ae29322b86f02241658041386e4f4c814830d33ae03f4e6380b9250154bea979b0b22c20b2c0449cb534826d94a5e9c5b20ba6c34893986b20126d6cbf48fe9314e244448d89c10e861c9ca0596f2a97b6c2ca979cb5348252f48b089ad01120b2cc2e809f13667004d8b86a10d4656048da9aef2c52470cdb09933210a00d4d9e97a737f572d64d68901396a6374c2e89b2aa5f6c2c8b087b12a5e24044d691631cc252d4dc29629211d6376e2d9163361a61ac8048fe8aa5f2404444952f34826374e3787b121162144e699b8536166d74b549161085602241659893040e51fc82e9bb720026afcd9c88fb1366010c3e5853d135a5c4c91a97b5383a05fc0af996726c1624e4449a4131ba1ec48459cd3370a6c2cdae96a922c210ac04489ad02fe624ce009713136652dcc1291f525a6467c29e815f296664d4b7d98b0a6c35bec7b9552faa5e46ec3d89361348240eca3f99c5380a46143f09690a07746ecd209b650f624d8448d89112a5e1a6c81d886b24025d0c4e087450e4d40ee8dd9a4138dd4806dad920120766b747b09594aa5f1a6ca975b0bb61641743d88fcd110668bc42e8207270251fcce294032e427024d209685008210b4d1795251db2134c8b1931f34d554963d89a412a4a26cc4d6815f2d0a0104165842d345e4d2c3099b39224a446c77f8f7d0f025a8cc6998f1394e1344a44921921fe3dccbfb970b24ae6aba9a5d68500820b2c9a593ef0d463fa4e2b8f7d0622022489298f129ca39dc0a497eca7df5a140209a41135a0b2c8b193ef09a6729c0a5814906ae48bc06396caae431ec47e69a412375500ed1799c528fe1ec47e6940334825c82d85c7b1110668bc42e8fcd2d0a6c2c4d99579392a480489a80891eca26b4436842d0f626904b8395ef3646052480a908f2b5a6dca7b2c7b11f9a5a14d1792010112220c42e8f65226a481caf98543264e5374d7e9c952af26c2c4d982cb085a6904b838149135a057ce3286090c1a18549b69935014247e49269a41135a1ec49eb91351366220c35086a3300e715c7dd88a529113eee4d680411f7646c4a9d81ab2d3a1904e5e901527114936926916325225434b6852919366057c02082cb11e6458c8cb93491d4e134cc9a9cbd01423dcca2e80930c81719602094b72bde57dcb65840d38c955e63d88fcd2d0a68bce4a913cad0b5a14abc9a12b75326c43d89ba9007a4a447e58fcd0856447434d89ad01124fe4d5a91f128564d828f8d66923e26af4e81542bae26245ca1596e2a7f3022401e87b127f248d473b92311cf239b4208936123765c4c87284a92bb26a0aa2ed4210c1248d29fcc07d018648c288ecfcb13626ea4948911d27f251743d88883345e21747e696411ece217c4339819040e67144d681e92a4a59e4b36987b263e6bf49eb89b32ce241bc2d8919702be1d14e1995731eae47da7b3cd1d13622ee47b38e571caa6ea4a1192911f9644745a48ff3368e548cda587b11f9a5904215803d28be3384602808939a26ea40448c051a3a2ee44d892911f9644745a48ff30f623f34b20945d110668bc42e842b007a517c7b38e5319c2740443788630c123334e309ae3135a2f3460c95df25be686486e93ff2f9e366cc8c9a172a4a6724d7e93d7136636b4a2789c125ca64343a29a0333324bb4cfa989526264c3cbfa8c432cd205ec16e9506b9a32cd481f923539a26d64ac4950b23923fd4e30841318864264dcd89ad179a3064b3792d125d2580cd1f90dd1b36644c78c98632a4a4b94d019313136636b497698952baa0bace2e511d8f6210ac7e68e571caa394c05f808922393f2e7638c0525226ea4a2f8f671cae395472989b111061ec467082051f964a44dd489b1279265244d9974b040a4f24ca489b30a6626c44d6815f3752))) (q (ReplayFast.packedGroup 6 0x4cbc82999d927434e8419c9570a91f445c044842b01f9392e725948f280a24044d681e934260b2c01d80890f4e23d447c98072e2626c4872908b08563b9aa47d48f1d8e147cd0982cb01120814b9a96eb1cba523c7639a13059672b44d789ad21f60314807842b37dd392ea0287a7280a392cc7689b09c97523cd098e4b136654bca4793c10a965534d099cad280a24049ee837d135a553428f841f01120eb41659bef02be394c01d80fd291239b4e6a552fa80a2404c0388f4a7834f04a47d48f267626baa47da1300825014d0987a7291e5014a979b233426240485889ad2e260224843842b3425421e84393452ae626ccb0589b0a91f523c8839a1331ae26c2883d107389a26c2843d70f210e5ed2d91d4053646240488c8e6134260b2c7be94332ea6559cd098e611efa50cc1659753280a1e9c74f9b2312020c4445686a7069e3faaab3d5671e0a3c0c77f876538b25204d8a8f390d4e1c74cf593031fb93df67be830d2acf4464d099567280a1e9c8589b231d3e6e7ca979a13059626b47268f8d1cae446404491350a4614940ff825d04e648142a193650a8650144d690b134260b2c044952f345e53ac9f5962b2b7a071ca6381eb1dea52529b2d3650e3a399ccb291e72bc242b4b155205a26a50144d687a71d3e684c165952f240a4facb5b81c6aacf07fcab356b7a68a10acb5b4e4d9c9a684a7c6c9ad1f1a60aca098e67365226c2730da13280a398499d89af018a4e8ce3789b0a74710b49d14e61935a501448089b10f3e399c7309405136257bc7bb9790aa5f4ceca9794052e7e65944d6573fb00e6c8acb2d965135d4e8e43693a2aa5f50141bc89b1342654bcc6b89aea80b50141bc89b106e21ec44448850a80b26c4a02973f3426696c1658c05199a347486e99e72a2e6554a02933ab2ab399c4d655179ab64cec3d889af188a545ccaa8b493652532c96689ad179a737416e992b1f524164a2292d1018a635c7789009345e3064a098d3127fe2ee48639ad7379e5eacd0c9aab32f659cc78c5ab1b5625104e524f199a3a3c646cd964d1f3a6404af259e7a80a07fc99d89ae9de3684cd2d82cb08560224778973f280a716c4d899e72a42449c90589af2b0659a4e4190d520b267bc2a98ef71d7e26c4b9f9a1333ce0b2c215804134d66ac4c8195a31efa3dbc4d696ef2b9d67bed099c8338b6482ccf795831e82449c4d78faf011210ace2c9009261a26b4814942130da3c5c444954eb0db61b44da5669a24e26bcd0982cb008203f4afb9669017a60a44449c590c126192ad1d5a3394a26b2e41d127135e10ac05e888938b216c4aa7930d284172ae1bc9caab207133cc8159e7a80a6e7c99d89aea80b684cd2d94050296679aa02c205135a684cd2d9cad1c965cfc165808908560104a029c832f3150164d79405222e41649ad919f13626db41ba9a9521ad720ed099a5b01120b2c7259cad008210ac28f8375390659147b989ad26723bc4ab39a0d2e7e5b444d89a13008213448dd927aada35b449ee855701fa04bc7609ca503766842b68c9b12e7e26b4d2d9a130a3e0b2c1ba9645011210ace418f732da2392ce568041398e2d24bd695270622559c0a6944b1ab61ec48638e49116223d48dd9c3135c6711c38d8e4eae7f26b40bd89af02fa05e4c039a1334b64cec28f900f2e7e559c0d081a334b6684c1658089135e4cec28f95490856720c7258041398e0eb48ff9c9f1ab6696cd0982cb011226bc99d851f0856720cb2295231b5a72344d85523935e696c99d90c734262d2416580890a3e55247b997ad28966b8ed098ccd35c6310cd2d8c051772548c9668ff3288a657ca8f89af267634746709ba91a622f34d6b9a1939ce535484c5c9f811210ac2078413393e5722bccd3c1267547fe1ba851f23fe26ccd0982cb01123b1caa489ad2f3255ec4d85799922e26c2abdc7b12af5674e48b9a1333a65e644d698072da2442ac0cd05333b1442e72e933b1d8e442c10282cb3419397699d842b0112147c72e533b936226b4a97933b3032081cd859a8d13665ba429e967922c21ec4215953d2ea269048dd961121b2696c8b082cb00824cbce04808906e252dc41991252bee101c74c83cf062e0c6499c99d9202d3a661cf8e98a6774ceca979b0b22c20224d4689b3085601041659a4120ba14f44d684d92a7a61740af970906f25bec44485b13052608c9cf5709b6166a344d9905d0a7a4ceca979a5b2e126904265916105965a54044842b02fe1364a9e815f35ba40241bc96fb1fd27014c1193492e6a42948d4906b2fe54e7e9cf945d3865417699d84cb361645841658041351a26ccb4a80890856716c82e9b0d221a5c7cc359ba120be60cc8049bbd1fd245f4e2d9b0b22c24174c19842b0112417cdd0971f221a6a344d9933b2d2a3ddcd1689aca2fb45f47bd89ad02fe4d14d1681c91c8e3b3c0a59d0cb45b6ef426582cb008202240bf9a2d268a573c0e48f6f02964e24b618749277d4ceed8591610f6210ac8dd89ad26763bec77f8f770d463fbccca84d302960524bd3930d1dfa716c82e9ba1377a572c7794efd8f626c2c8b0842b26763ddc3518fef1df626b477f999502925e9c986814b09a63bf41658089351a26ccc2e853d02be22248cb85b13672081cbf59c331ee6180c81f533bb61645848dd82cb008226b4d4689b30f62) (q (ReplayFast.packedGroup 4 0x22244d856bf936245849869bc32d7e47f4215888906f226bc06080c5057a26b4c4c8551223645cc2d8954f22324584de189af261a0324e34888910aa1824e2d986908560224a3b970d2bed446629e9161378626bc88c82bd135a62642a896cf03260b7404481ff2cfe52cc82a994726ee3ac47379bad1ee63b4476e9764a23745844d6819305ba0af488c81ff2236022489a8edb2e1e61f4b2b83d304e609847d697a4a61b4584de196bf135e0af4a5789acb8d31ec44d856bfad7e392ab74d1612dd2392ce34819301120de415e842b261a73a4020978b3956557c1869ab1291d4c368b0842b06f25ba49865161a2c226b44d8974d1cce6f0ede1933a9db76f0c76d5173b78645cae2ddbc338b55d36de1974cb6536f0cd945badb7866eb44da570fb7865c3ab5fdbc32d7d51dede1947713694026de19008add35ba4de1dbc33a2a684ade1dbc3135e6db41c180811362147c1069847234e4584c6d83bf2b6d6f0ede18e4ab08f26b44d7820d0ac6611ca6d5a13a676392cd098205136226b429a910b33a626cc0af953f06ea702499782cb03d24cf4d09933b1362392c4d699d3136654fc997815f22161ec434d9b253306414cc0c93a0a67b4cf493c9035280a104ccc186a10d46601c7cf96f730ce542299ec457267a6764ab85405b426) (ReplayFast.packedGroup 2 0x4584e349bc3135e07fc15e930d135a392ca5798992fb61574ab289b1365222249d496bf222e4024d979b032dd1392e8b08e4b378626bc4d682dd38d205ec9469c2513615afe8b09c69378626bc0648850a61b4584de189af38d24c3406496bf10a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008240800000000004000840000000000001000a0600000a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008240800000000004000840000000000001000a0600000a0200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008240800000000004000840000000000001000a0600000a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 77, 78, 85, 87, 100, 154, 159, 174, 219, 226, 229, 235, 250] 0x40008240800000000004000840000000000001000a0600000a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)

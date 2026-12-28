import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1816fb2a8)) (leaf 0x3785f0a013e2684701e)) (.fork (leaf 0x3383705009e1282300e) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea35462895)) (.fork (leaf 0xda1942682d) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc217c2b84f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x11e23445883) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1622b454831)) (.fork (leaf 0x1ae17c2b847) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ea1d432835) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf15db256))) (.fork (.fork (leaf 0xce12423843) (leaf 0x610a212422843084)) (.fork (leaf 0x1422644b889) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x10d1a7)) (.fork (leaf 0xb615429813) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c631461883)) (.fork (leaf 0xe619c31843) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a224446889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x17e2dc59837)) (.fork (leaf 0xf61742d84b) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1ec3585b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233c48851)) (.fork (leaf 0xf21a432829) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf616c1d81b)) (.fork (leaf 0x17a2744d81d) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 59 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(bitC h 18 1 0 (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 45 [46, 37, 61] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2b3)) (leaf 0x1c629451883)) (.fork (leaf 0x1a214427811) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1021842c821) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2744680d) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21642b855) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de33c6388f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d62ec5588b)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d439865) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x10e1c5)) (.fork (leaf 0xea1a432825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2744c895) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc21742d81d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021fc3b83f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b635469853)) (.fork (leaf 0x1d61ec3584b) (leaf 0x131832))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x720dc1a833)) (.fork (leaf 0x14227c4b88f) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 1 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 85 [93, 69, 117] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1568fc)) (leaf 0x14227c4e821)) (.fork (leaf 0x1a21442784d) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xde1ac3384f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e638c698b3)) (.fork (leaf 0x19a2444688b) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x2023846f8d1)) (.fork (leaf 0xee1cc33857) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1de37c688cf)) (.fork (leaf 0xd219c23827) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x18620c21803)) (.fork (leaf 0x13e2744d88b) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d22c454889)) (.fork (leaf 0xe615c29813) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61cc29833) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca1d432863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x10ea1b)) (.fork (leaf 0x1a625c49883) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b616c2984b) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1021f43d86d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1a233448851)) (.fork (leaf 0x1d61b43582b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca2b4528a3)) (.fork (leaf 0x104151) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1b23544c859)) (.fork (leaf 0x1021c428831) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe61ac32863) (leaf 0x12789e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x19e27c4780f) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1b21642b819) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1de3b4758ab)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21a433865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xb215c23817) (leaf 0xb6565234))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21d432855) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a232462889)) (.fork (leaf 0x1ca1b432845) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xca13424845) (leaf 0x5602c)) (.fork (leaf 0x1ae27c4c897) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0xc21742a81d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x18624c41803) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e636c698c3)) (.fork (leaf 0xda1ac3282d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xda19426845)) (.fork (leaf 0x1be27c4b88f) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 82 [81, 86, 114] (by decide))⟩,⟨(bitC h 39 0 1 (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x184f022aa)) (leaf 0x14227c4e899)) (.fork (leaf 0xa213c26849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21bc3582f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x15626c45883) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1622b448831)) (.fork (leaf 0x1ae1dc2b817) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf21dc33837) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be344678c7)) (.fork (leaf 0xee1bc34867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722844c889) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1622a452889)) (.fork (leaf 0xe616c2b853) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61ec39853) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ca324628c3)) (.fork (leaf 0xea1b432863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x340580a012223846010) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x17e2dc4b837)) (.fork (leaf 0xf617c2d853) (leaf 0x121812))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf61cc3583b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c234466891)) (.fork (leaf 0x1d61b435863) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2943283505a09c13025842) (leaf 0xda19416825)) (.fork (leaf 0x1422744681d) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 60 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 84 [82, 88, 68] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 53, 101] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2bb)) (leaf 0x388590aa14c29051822)) (.fork (leaf 0xc214426811) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c437831) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c32863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19e2444788b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e62dc59833)) (.fork (leaf 0xf21642b849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021e43b839) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c4784f)) (.fork (leaf 0xe21a433865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xba1540e815)) (.fork (leaf 0x17627c4d88b) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2b4558a5)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb4561234))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ba3546685d)) (.fork (leaf 0xea1cc32855) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1a432825) (leaf 0x12a824))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x85)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1722dc54839)) (.fork (leaf 0xfa1742d84d) (leaf 0x123896))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x12622c41803) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21b43584d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xf61cc1d833)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(start h 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 89 [91, 121, 25] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 86 [85, 82, 94] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1578fe)) (leaf 0x1822844e821)) (.fork (leaf 0xc214427811) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1822f45689d)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15a2744888d) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1762d459833)) (.fork (leaf 0xc21642b855) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc33857) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1de3446784f)) (.fork (leaf 0xce18c23827) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x19222424809)) (.fork (leaf 0x1762744d893) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1762b45588b)) (.fork (leaf 0x1aa1742c855) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ca354648c5)) (.fork (leaf 0xea1b434865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023fc778df)) (.fork (leaf 0x1aa2644a893) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b616c2581b) (leaf 0x122894))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ae35469893)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xae15429813) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61d439853) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x202304588a1)) (.fork (leaf 0xe619431823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ea2d452835)) (.fork (leaf 0xf21642a819) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de3ac718ab)) (.fork (leaf 0xfa1ec3583b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21a433829) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x17a2744d895) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xae14c23817) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d432835) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1da344668c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12b826))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x6a054)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x124898))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x2023c4778d1)) (.fork (leaf 0x19224444809) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1aa34c62855)) (.fork (leaf 0xe21b43284d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xee19c2b847)) (.fork (leaf 0x17e27c4781f) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15587a)) (leaf 0x3785009f1342584701e)) (.fork (leaf 0x3383705e0a013c25046) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1aa3144a855)) (.fork (leaf 0x10a16d) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xbe16c2b84f) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ee3d479873)) (.fork (leaf 0x13623c45883) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822c456831)) (.fork (leaf 0xee15c23817) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21dc39857) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1a433863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x640a813024043084)) (.fork (leaf 0x1422644a889) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1622a453889)) (.fork (leaf 0xe615429813) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61ec39863) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1c61cc33863) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a228448889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x17e2dc53837)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d21a432829) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2844e895) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 60 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2b7)) (leaf 0x1662ac51883)) (.fork (leaf 0xe214426849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c43786d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17a2b44e83d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19a2b44680d) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e62dc598a3)) (.fork (leaf 0xc21642b819) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da39471865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1de37c6788f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd216424809) (leaf 0xde13c1780f)) (.fork (leaf 0x17627c4d893) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1622b45588d)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1d439865) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x19e324638c3)) (.fork (leaf 0xd219422825) (leaf 0xeadce252))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c460881)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1822e45b839)) (.fork (leaf 0xfa1742d855) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e635469893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xea1cc1a833)) (.fork (leaf 0x17e2844f88f) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 3 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 86 [85, 88, 70] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x188f0a2ac)) (leaf 0x1422744c821)) (.fork (leaf 0xe214427849) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1be17c2b84f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e634c59873)) (.fork (leaf 0x19a2744688b) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1762d459893)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be3446784f)) (.fork (leaf 0xde19c31847) (leaf 0x12d82a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1322240c809)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1762b4558a3)) (.fork (leaf 0xe616c29813) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ca19431845) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1b616c2981b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1021f43a85d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 61 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x16a2b4548a5)) (.fork (leaf 0xae15429843) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619431823) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1722d44a835)) (.fork (leaf 0xc21642a819) (leaf 0xc758730c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3ac718ab)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21a433829) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xee15c1b817)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xbe15c29847) (leaf 0x11b806))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d42a835) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b234464889)) (.fork (leaf 0x1ca19422825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xca15426845) (leaf 0x5b036)) (.fork (leaf 0x16e27c4b893) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17a2ec5983b)) (.fork (leaf 0xba1542681d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1101ef)) (.fork (leaf 0x13224444809) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e636c69853)) (.fork (leaf 0xfa1b43582d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xbe15c27847)) (.fork (leaf 0x17e27c4b81f) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x185703604)) (leaf 0x1822844f89d)) (.fork (leaf 0xe21442784d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xbe16c2781f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13a2444688b) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1141df)) (.fork (leaf 0xfe1dc39867) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1a433827) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12620c09803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d22a452889)) (.fork (leaf 0x1a616c2b853) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61cc31853) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1b432863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x13625449883) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e23b4758e5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e234466891)) (.fork (leaf 0x1d61ec3686b) (leaf 0x1308b0))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xea1941a825)) (.fork (leaf 0x13a2544681d) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 60 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2bf)) (leaf 0x1ca2a4528a3)) (.fork (leaf 0x1a214426811) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b235464859)) (.fork (leaf 0x1021c434851) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xce19431823) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19e27c4788b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e62ec59893)) (.fork (leaf 0xf21642b819) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239464869)) (.fork (leaf 0x1021e434839) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd219c32849) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xea1541a815)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2b44682d)) (.fork (leaf 0xee17c2c857) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ea1d439865) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x19231c62889)) (.fork (leaf 0x1ca1d436865) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xca15422843) (leaf 0x87)) (.fork (leaf 0x16e2644b893) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1722dc4c839)) (.fork (leaf 0xfa1742d81d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x18622c41803) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1b435865) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x20230440841)) (.fork (leaf 0x1be27c4d897) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(start h 7 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 86 [94, 70, 22] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x18c7112ae)) (leaf 0x340380600a113c26048020)) (.fork (leaf 0xe214427811) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be35c4b857)) (.fork (leaf 0xde19c2782f) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1021842e851) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e62d459893)) (.fork (leaf 0xf21642b855) (leaf 0x11e88c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de37c678c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762744d88b) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d62b45588b)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1aa33462845)) (.fork (leaf 0xda1a432825) (leaf 0x1298a2))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21742d855) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d61ec35863) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 62 7 (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 85 [86, 69, 117] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x16e2a4538a3)) (.fork (leaf 0xb615429843) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61d439863) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x18e31461883)) (.fork (leaf 0xd619c31843) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14224446889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2e45b8b3)) (.fork (leaf 0x1b617c2e85b) (leaf 0x120890))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1d638c5586b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233c66851)) (.fork (leaf 0x1d21a433829) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x13a26c4681d) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822c4568a9)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xea1942a835) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x79072)) (.fork (leaf 0x16e27c4b817) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc217c2d857) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x2023c4768d1)) (.fork (leaf 0x19226444809) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3746a895)) (.fork (leaf 0xfa1b43284d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbe16c2784b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 91 [92, 89, 95] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x181efc2a8)) (leaf 0x3785f0a013e2684b01e)) (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ea35462855)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1762ac4d83b)) (.fork (leaf 0xc217c2b81f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x13623445883) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1822c456891)) (.fork (leaf 0xee17c2b817) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf21dc39867) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2402803004003004)) (.fork (leaf 0x1722644b889) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x15229c52889)) (.fork (leaf 0xe615429843) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x760d419823) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61dc39863) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c634c61883)) (.fork (leaf 0xe619c31823) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16228448889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1b61742d84b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d21a432849) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 59 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 84 [83, 82, 68] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2b5)) (leaf 0x1c629c51883)) (.fork (leaf 0xc214426849) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc2782f) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa2f45689d)) (.fork (leaf 0x10218428821) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19a2744680d) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xc21642b849) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de33c6384f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62744d81b) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17a2c4568ab)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1c23746689d)) (.fork (leaf 0xf21d439835) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x10f1c5)) (.fork (leaf 0x1ca1d434865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023f460881)) (.fork (leaf 0x1aa2744c895) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1822e45b899)) (.fork (leaf 0xba16c2a84d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1021fc3783f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1be2844f897) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 2 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 86 [85, 88, 94] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1887092ac)) (leaf 0x1822844e899)) (.fork (leaf 0xc214427849) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde1ac3382f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xbe15c2781f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e638c69873)) (.fork (leaf 0x15a2744688b) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1762d4598a3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023846f8a1)) (.fork (leaf 0xee1cc33837) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be3446788f)) (.fork (leaf 0xee1bc33863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12222408809)) (.fork (leaf 0x17627c4e89b) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xe616c29843) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1aa334648c5)) (.fork (leaf 0xca18c22825) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x110a1f)) (.fork (leaf 0x16626c49883) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b61ec2d853) (leaf 0xced96242))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1021f43d83d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d61bc35863) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xee19c1b827)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 61 6 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ca2d4528a3)) (.fork (leaf 0xb615c2a853) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1be3746d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xd619431843) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea2e45a895)) (.fork (leaf 0xc21642a849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3b47586b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21a433849) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62ec4d893) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xee1642b817) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1c237c6d89f)) (.fork (leaf 0xf21d432835) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b232462889)) (.fork (leaf 0x1ca1d432825) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca15424845) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x10e1b9)) (.fork (leaf 0xfa1742a84d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x10d1ef)) (.fork (leaf 0x18628c41803) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1e636c69893)) (.fork (leaf 0xfa1b43584d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xea1942a845)) (.fork (leaf 0x13e25c4781f) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 82 [81, 90, 114] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 27 1 0 (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1857032aa)) (leaf 0x14227c4e891)) (.fork (leaf 0xc21442784d) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21bc3384f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1822f45d89d)) (.fork (leaf 0xfe17c2d84f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e22c456831)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf21dc2b837) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de344678c7)) (.fork (leaf 0xde1a433847) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11620c05803)) (.fork (leaf 0x1b22844c889) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722a452889)) (.fork (leaf 0xb615c29813) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec39833) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1aa334628c3)) (.fork (leaf 0xda19431845) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x12e25449883) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b617c2d84b) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c234466851)) (.fork (leaf 0xf61b43584b) (leaf 0x130830))) (.fork (.fork (leaf 0x10314b) (leaf 0x15a29416825)) (.fork (leaf 0x1ba2f45089d) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 60 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 84 [82, 92, 68] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2bd)) (leaf 0x15a2a4528a3)) (.fork (leaf 0xe214426811) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1c23646a859)) (.fork (leaf 0x1021c436869) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1822fc5b89f)) (.fork (leaf 0xce19431843) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1b21642b849) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea39462865)) (.fork (leaf 0x1021e434859) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21a433865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13a2540e815)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x15a2ac4682d)) (.fork (leaf 0xbe1642b847) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fa3746689d)) (.fork (leaf 0xea1cc32835) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xea1b432845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xca13422843) (leaf 0x7)) (.fork (leaf 0x10f195) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f22e45b899)) (.fork (leaf 0xba16c2681d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14622c41803) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b635c69893)) (.fork (leaf 0xe21b43582d) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1722dc1c837)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(start h 6 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x18bf102ae)) (leaf 0x1c22844e821)) (.fork (leaf 0x1a21842884f) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1bc3382f) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x17a2d45689d)) (.fork (leaf 0x10aa13) (leaf 0x12681c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2744888d) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e62d4598a3)) (.fork (leaf 0xb215c2a849) (leaf 0x11e80c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1a233c4784f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b62744d893) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d62ec568ab)) (.fork (leaf 0xea1642a845) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1a432845) (leaf 0x129822))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023fc778bf)) (.fork (leaf 0x16a2744a893) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1722dc5a899)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1021fc3d877) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61ac3184b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xde1ac1782b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 62 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca2d4568a5)) (.fork (leaf 0x1a615c2a853) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac33863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14224447889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf617c2e85b) (leaf 0x120810))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a233c66891)) (.fork (leaf 0x1d21a433849) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2744d895) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xee15c29817) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1d42a835) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19a3144684d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x109145) (leaf 0x73066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfa1742681d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023c4778b1)) (.fork (leaf 0x15226444809) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xe21b43282d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xa213c2684b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1558fa)) (leaf 0x2f85009f1342584701e)) (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ea3544a855)) (.fork (leaf 0xe21bc3584f) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfe17c2d857) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x15623c45883) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e22c456891)) (.fork (leaf 0x1ae15c23817) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc33857) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xd219c31827) (leaf 0x12c828))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722644a889) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1722a453889)) (.fork (leaf 0xb615c29843) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf61cc29833) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x19a324628c3)) (.fork (leaf 0xda1a432863) (leaf 0x1288a0))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1a22c448889) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b61742d81b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xf61cc3585b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a233464851)) (.fork (leaf 0x1d61bc3686b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7a0d416825)) (.fork (leaf 0x1ba2844e895) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 60 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 84 [83, 92, 68] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2b9)) (leaf 0x1c62ac51883)) (.fork (leaf 0x1a214426849) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c437869) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c32863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e2444788b) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b21842c857) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ca38c62865)) (.fork (leaf 0x106a0b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b627c4d893) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da2c4568ab)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba3546689d)) (.fork (leaf 0xfa1d439855) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ae324638c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xca12422843) (leaf 0x5)) (.fork (leaf 0x1aa2744a815) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xba16c2a81d) (leaf 0x123816))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1da394668ad)) (.fork (leaf 0x2022043f879) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21b435865) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1be2844f88f) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(start h 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 86 [85, 88, 118] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x15787e)) (leaf 0x14227448821)) (.fork (leaf 0x1a214427849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xde1ac2782f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1822f45a89d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc2b837) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de3446788f)) (.fork (leaf 0xee19c31827) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb212423809) (leaf 0x15222414809)) (.fork (leaf 0x13e2744d81b) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1d62b4558a3)) (.fork (leaf 0x1aa15429845) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x19a32462845)) (.fork (leaf 0x1ca19431825) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13a2644a893) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x122814))) (.fork (.fork (leaf 0x10a139) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1021f43685d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca2b4548a5)) (.fork (leaf 0xe615c2a853) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf61d439863) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023045e8b9)) (.fork (leaf 0xe619431843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x11318f) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea2e45a835)) (.fork (leaf 0xf21642a849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1da3ac5586b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21a433849) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1422744d895) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xbe15c29817) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d432855) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba344668c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x6704e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2ec5583b)) (.fork (leaf 0xfa1742a81d) (leaf 0x124818))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x114a27)) (.fork (leaf 0x15224444809) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ba35469855)) (.fork (leaf 0xda1ac2682d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xde19c27847)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15687c)) (leaf 0x1c22844f89d)) (.fork (leaf 0xa213c26811) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc35867) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15a2444688b) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x16e2d459893)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023846f8dd)) (.fork (leaf 0xfe1dc39857) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c6384f)) (.fork (leaf 0xee1a433827) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x14620c11803)) (.fork (leaf 0x13e2744d893) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1722c454889)) (.fork (leaf 0xe615c29843) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61cc31833) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x19a31461845)) (.fork (leaf 0xea19431825) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16625449883) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf616c2984b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x104a07) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e234466851)) (.fork (leaf 0x1d61b43584b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2744681d) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 84 [88, 92, 68] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x63e)) (leaf 0x16a2b4528a3)) (.fork (leaf 0x2a0340380600a213826010) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23646a859)) (.fork (leaf 0x1021c434831) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1c619c32863) (leaf 0x12781e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13e23c4580f) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1b21e42c857) (leaf 0xc658523e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d239454869)) (.fork (leaf 0x1021e42c839) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd219c32829) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17627c4d81b) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0xbe1642b817) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xea1cc2a835) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1a232463889)) (.fork (leaf 0xda19422825) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x4f01e)) (.fork (leaf 0x16e27c4c897) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f22e45b839)) (.fork (leaf 0xc21742a84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1de3ac6786f)) (.fork (leaf 0x14624c41803) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e635c69893)) (.fork (leaf 0xda1ac3284d) (leaf 0x107607262))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xba15426845)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(finish h)⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨(low h 40 [39, 38, 48, 56, 8, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x18ff1862e)) (leaf 0x1101a1)) (.fork (leaf 0x1a21c42884f) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee35c63857)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1021842e821) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1762dc598a3)) (.fork (leaf 0xb215c2a819) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1e63ac718c3)) (.fork (leaf 0xee19c2b837) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be33c6384f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xda1341680d)) (.fork (leaf 0x1b62744d88b) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1d62ec558a3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0x1ca1b434865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21742d84d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1b635469893)) (.fork (leaf 0x1d61ac3184b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c4d897) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 63 7 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 85 [81, 93, 117] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x34c398570a814e28843026)) (.fork (leaf 0xe616c2a853) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61d439853) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a631461883)) (.fork (leaf 0xd619c31823) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16224446889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x1b61742d853) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xfe1ec3983b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1a233c64851)) (.fork (leaf 0xe21a432829) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e22c4568a9)) (.fork (leaf 0xbe15c23817) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ea1d432855) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2102202402803004)) (.fork (leaf 0x13225c4a889) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1762cc5583b)) (.fork (leaf 0xc217c2d81f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1922a444809) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1b43282d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xde1ac2784b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xaec70e42a794fe292a136cb3f04d90a8e5b9821517a207f2095cfd702563f62150ca5b04cd0a7e5f38306853b3cc42508f32853710dc32b42999e0a3c6214acf7102523dca147cff9051d0a4e29d8652852323545ba412f825e400a147c12f20010a06544851516ed09fe32e8be50ca509f61848be3060909ee5b8891110b6035e5b8887301ae21c213cc78f0ea909d6365827484ef3ea42d88faa825f3ff40978ffe84eb296c3ca8a83148509ce5b9821503fa2f445bd4271915a22ac08a426f8ffa30c43ff426d96862e22135c8a7114a0452134c79b0fa5085610a8b7284cf1e5453f8a4284cb091c18342638fa630c43e842618b422fe42d1425f93e2045212ecb7704822fdc1ff424188062dda11ec8a316f908d619f830e8467195c5be422b929625f210bcb75168a232a108cb7d1136083e5998b18841708ec1874203861e2fa418441ff893e126c08b41fd841e2dca0f6cb2d15d22d5a0efc5290cbd077622984550225050609f8141022d076e32981d988a2113c08940e39416038c50741d78812103c08b41d1a03e40ba0aec15d1cf907260ae8e7a838b057473c41bf82ba39da0d7c15d1ce904d609a8d92835b04d46c841ab826a363a0d4c1351b19069e09a8d8a829305246c241a58292360a0d1c1491b0106860a48d7e833f05246be414f829e359a0cec14f1ac9066e0a78d62832f053c6b0418b829e357a0c4c00b1aad05de0a88d0082eb054467f417382a233f20b7c15119f505b605e8cde8297052c667416b829633320a6c14d1981054e0a68cbe827732c40a9813b194505a60a98c9e82cf2db441f416596661d9445d41638896044a0b0cb770c22057e1c783fa82bb39c40008e7282b7082c5b94159953e2a8408a415799ae33643b340c78efa031c5ba414f9ab604846ae41499af235ec0a3cb7303362dea0a1cd69179635aa09ccd951b2e04de0e78b72826b361c0938d888247351c6a28bc31a35030e69781228017002c6a08d2f0266002c0a281511a82030c6788d011a26002c0a880bd1a82030c6a18d271a52346c6878cff02ae33ba099cd05177e341a061cd2f19ce2ecc674400b82b2030c0a88d03028a33d40a78ce50296335409b81350272050c0a38133001640b48158c648017002c6394133826632020a3c1471915050e0a18c98827304e46544135826a32e209bc149198d030e0a88145017a052c0a68d171a32341c6808cf119e633a46708ccf1982056c09d81371942328c64e8c910186323a0adccb1195a1faa0acc151028a02f46958d2d1a3605546898d0119e6055e66f8cd7175633620aacd1b1a0a2eec683415382a6323408d8c8e82a704dc648415199ee049467c4145817a053c67140bd82a2054c0a2813b026e32cc65a8cad1942328c64e8c91017a323a0a9c14d198505460a58cd0829f053c0a681491989053e0a58cd2829b32ec0018cbc8297332408f8cca829304d40a28cb6826b04e409a8ca68273050c09c8c968287051c0a18c88828f051c0a4902b2052318a0a4c00b18e1051e0998c7e828b04d409d8ca4826b04e409a8c948273050c09c8c868287050c0a29029204e31820a2c00b18dd050e0998c7c827704d409b8c92826b04e409a8c84827304e409d9027204a317a09dc00b18d904e60998c7a826f04d464181370272408c8108c5a8273002c6344137826631da09ac135026e40948118c5c826f002c635413598f204ce5b58c7480172d9c63340098012306c005413180123064005412f8012305c005412b80123054005412980123034005400780122fb40054005800a2e640034127800a2e5c0034125800a2e540034003800a2e4c003400180022e44001412180022e3c001411f80022e34001411b80022e2c001411996da2da45c2411796d62d9c5c1411596d22db45c0411396ce2dac5bf411180162d94004410f80162d8c004410d80162d84004410b96b2002a07ccafd001503ae57c800a81cf2a4400540e592ea001a071c973000d03864b8800681bf25bc00340dd92da001a06dc9430005036649b800a81af212400340d5908e001a069c825000503463c28006819f1d4c00140cd8e8e001a065c743000d03263a08006818b1c2400140c38e06000a05ec701000502de00386f7000902ce00386f5000902c600186f3000102be00186f1000102b600186ef000102ae00186ed000102a600186eb0001029600186e90001028e3718008813b1b8400440998d560022048c6a90011023e1d28004811b0e84002408b873e0012044c39d0009021e1cd8004810b0e64002408387260012040c361000101fe1af800080fb0d74000407b86a2002203cc1af000901de0d6800480eb06ac0024073834e0012038c1a5000901be0d1800480db06840024069833e0012031c19d0009017e0b7800080b705ac000405782d2000202ac0e10009014e06e8004808f0364002404181ae001201fc0d5000900f606980048077022c0004037810a000201ac083000100ce03f8004806301e4002402f80ee0012016c073000900ae0388004805301b4002402780620002012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3a0c1a38e92869f0d3c75043779d563ab20aece5302b9065e728819682df393c0b743519c9605aa0d7c411035e0d4472483771cb10d461a88e66882338cc202ce1f06a738241a6cdf3069737941a4cdcf034f36ec0cfc1391b4d062e6a5815682730cec09c81a7033e35b46a4818a827304e46cc433b9a660a566848d1c82a732740a941d19936054a0bbc1d102ee0d2480a417782ee40720e8c1d1052a0d24809429582ee406a095c12b1faa0d2c7e5412b82563f7a0e4c1c91fa60d2c7e441c982563f720e2c1c5069a3dba0e2c2951ef506fe0df834d1ed906fe14a8f78835706ac0df83471d3506fe1a78ea883573aac75a41a9835206ac1a38e9883570d3c75341a99d563aca0d1c1a303520d1c74b41a9869e3a920d1ceab1d6106860d081a3068e3a520d1c34f1d4506867558eae82bb05740d083771cc106861a88e6e832f07240cb83771cbd065e1a88e6c82df07140b783771cb905be1a88e6a82d706fc0b583771cb505ae1a88e6882d305a40d580ed1ae2068a0b4c1391b39055e0ab81a90342065c6b741578272366a0a9c16f0676055c0b5815302d20d4a194c33d022a1cb419443598cd61a041ac41db96fa1a440ed4403863206141454401823e1d643aa4093823e026c049436595ba2b0a0b8cb7b0d220d92090c1210a5a05ec0b84325823e1e3c19243ff82360ca211fc11f047d0d8e000836b0a560d8a1fec121038e06540b84279823e09e2105c31b04150fee2488bf909250fe63ea8c270fb50fde5208c371491079e1838bd9061506c609385af031e08640c081b083cb2dc40f28bc703cd0fd65be865d17d2195a1f9c65b16f90fc63298b7c87df166c5bd43ed91a62dd21f5c8cf16e90fa64688b7487cf23345ba43e5800225121f1c1250f19059e0a3816687c300041b143df824205c21edc11f012500e608d8038874f00141d343d78b3a2dea1eac5a516f50f4e2d18b7a87a316845bd43cf824e06c2106c20d16e507ae0f58b70879b07945b841e183c22dc20f4c1e916e10ab61568b7487970ff45bb43c990de2dc21dcc87116e10ece2028b7687630fec5bb43a5963a2df21d1cb1716f90e8658f8b7c872f2c6c5be419b96322df20b9c65516f9053608f875480130024372404f809e1c945b840ed833603b46a78d451a8e2042099cd050f62341a076c39702e634bc09981731a5e0e5c076814d1a4234240b7833b02ae05ac0a9835302d2326c5ce8c9c8267346c68f8133029903b668280ed1a0d078e0f18b70873f295c3d08a40873b2dec34f8b7b0332052207ec10101fa044a1cdc90f0eca1f5a1a9c353195d05ce0b98d3885830b047f9439985823fc21cbc1731a75055e0ab8cda86770cec675428d85122f3414643959dc2104477143939c36237c70e43819e6228a4799437f877e29021bbce5704fe39521bace291c56386c70e8e0f17d6381a1b9cee1137a3b8a1b7c8cb16e90d961c785a486c32dd434f80bb05490d7e56b8ac086bb040c36583108427084c5b9435b86e216b42be43599636275a10bcb750ef6085a1abc617037217921aac71712f90cf642b885d022909fe19e8b751269062618f830682eb09fc5be416d83860c1a0aac40116ed054642f88610229053e2cf8b7a8293187418b414582361c2a02fc05f0102044a0a1c9df13b6045209ac49d09322e1a061cee108423b8a05eca43189e28fa005c14306aa04d40a4814b1aee053c0ba816d001602f40a281511aae35146ac8d0502aa030c6838d470f6e3362061ccdf19e6030c6838d4719d21f7a061cd0119de33fc68a8d27018634f20b6c16d1a1e06240918d2282eb062409181751a4e34fc0058d5886ab04e46d041439b6a36cc1aa8da3028636921aac14b1ae606940d6819d8272367a0a5c19d06aa05cc69f814b02ea34a21aacd5502e634e46978d531a8e2f146a24173829634946918155029b04ec685414b827605b4688413b82e60d541ab814b029a0d4c09d435782ae33721aac33b19d90d4e1a98cab0e6232b21a9cb7716e632b40358caa86a3398c0038e64869f3a740028e9e869b3d941408f6686973f0c56f8fc485830b047f7866d1fd90b061608b7c8693403c098901082ef405c004901882eb05b468a817706760514678416d82ea0d240ab816c86930cec67743479d222dec1c88e8e854b0a945ba4345831e086410942d39c360b4c70e434396fa09ac12f8b168677339c0638ce8866f3b6c7778ef11dc23b8c76a8c011d950cd652d871512f90cce5be8b1d163e27c4135432f94b61c7c4be432d80020ec41b5836286531e44389870a864b27943ae875485cf1e3c3c8811483232dd434f819105572dd415580bb022d06465ba819105cd0c8e5be8b1718a22c720b1c44702c50abe1578b74864319645be4317871e166a180c87316e10bf6405811885ef2dc40bf821903d108fe11f809285e714ac2bd82ef8b5a16bc08b42ed81de03cc08942eb96ee101414042e9938e274408c407992b6294c4ee8b2f141501b65bd806d00f21682173c2b505590aae15282ab00da0b9615b811685c728b4518811885bf2dec2978abe84070cfc0da820285bb2dec1c385ad05b716945e8859e85af22144458b8884bf27cc12f42d58f2a292a161c79b13e62902160cfed1fde2cd215fc8e711c22e2215eca9f15810ae61ff8b76856737446f342a99c36)) (q (ReplayFast.packedGroup 6 0x7162c88f57038917262618f848b831e643ce81148b7f078c01781e88b7b071c0e5811283ab0c345e0830e83a7074c0ea811284ab225c4488b75067209545e0830c8b770aa471445b9850229fc53d8b77071e122a1c8c39116f516de5068c47141d11ce5b8804d064e11ca256ce1b05a23872252c4a5095a2e1a2dacb7d11462d141d145b391462dd22d8c31b03cd16a66a388111a8916960e6833906190ee648d83b8834f054c0c38db9034d168e205840d170d168653b8a4a8b3f075c1c283b28b3b294c520452f8cfa14ba12ac891112e2dd412a8339061d166e7668b771dde3bc42ccc3951daa165e75b8ebe8b2b3bac77683951d6e1042262cadd0989163e07b831b0d96079a214c28114fe0ec20b4c6170c462b54564400b830e10a40b48db70b26163c005416982d2002a2c9c2211b45130e7be847f1efd061e6b481871ad507465bd84c316e5054e0a9872303a116467ad8a6d1eb1163e0a580ec8b1b1e9c3ba814c81c31c5c1aa80e112fd162e0e186110bc916265bd838f0b0f18441f74585830a078a0a4c14916f5160e30f8613158515d60e681cf1581060610c81808ae70a0453d84948ae3187c3098ac88adf0e3c28284948adb1e9c3d581148ad32dc42b4804303f212422b4c0430071159e5be8b45072d15965a286a10929158e405871b093e30943ea456192ba1d94505455f984e284a2abc6130bc91556104820707a5146656a851884f31dd413c4553839a154619f827c8a9f0db429f454b92fe03844be454596e601945b9861d0332072c0ad453f87160f8204ac0b5012914f634286610cbd01de03b811688bb3c0478b8f2908b9137626e89848a6b105c08b44c78672131a297c0a70a0508be6e5822f1b9914965bd818f0b5e098225ece1b11d238720abc4bd05b504ee7928f3a824704ec09181568a473afc76a45219b9622046e6451f96e206d428e4165906a246c0b242219b9608846e644b19e6212c4799451d96e2045c23880490921053e5bd814f17ee0f4a28dc8ed02310de64ae8b6706f1146656e8adf09ee2dc228bc2c70519145604d828c8a1f1a8434883968a0f37c46fc4503830a0a1227fc66b0cbd13f619f830889e72a7c27944fb97f20f4227cce1b11da3872171cf3105c63cca27bc1850afd03561f480d506dd13d656e8ac089e7252c1f244f18c3e2dca277c3c10776044a128c24f04a2044a275c243048a044a273c31f036a0c22272ce7f12ba3a0225ec5ab097913065a2877b042e03541f4445d88b611a422e8f5108be06fc26044cd899a2dea26ecc211305133e0248116899b0e3416d44c99e523cfa04ac09507b5131e0e6830481eb019407a44c5867a2b02260c4611f0a13047c88fa11f5d130e7e6861f1f9d130609581c9025e0e640ce828f035912f62d48b8689770d045c344b99bf2383a25bcadd12fd12d656e84b392fe311c4c0430b860a2f5c18540cd8e3a25fc066830089431c440a240c992fa03244c2449f8e36202c3ec43578be20d5a24ec71f15ce25f224dc6070bc91266533871f0eca246c3e944978d221a841d140f98722287c24540eb81d603e4561449196e20f345e481ea891f1c540a2448996ea0ad40c681b6890f0ce4188448590b2215408a44838e2e0512240c52d0a56044a23fcaa316fa15145bd447d952a05d43488b7a847f05e40ca83de81e3112c078823e855f1d8c40487d68453216c48241e5844608a40ff404b809607920dbcb75055a2ed415740f5808603d40db8038830306040f4447b925a2dd223ccb7d0d2e0fc412c8257022511de1b683e08327064c1ef44758a861504089447396e218040c281e117aa078a238c219043a045a237c5390cd2197a16dc2db16f508fe060809b047d0d7e42d835e88db2df45978a95033511ae1e283c7022511a679f8f41053a3c947838f1088cf294c50541ed96f616ac34383d482632964098891d03d911967868f26884f3c3479044239dce3bf2208cebb1da10d4675d8ed6869f0d441a744059c4238d21bdce211c750cee19d8e0a86ef37d470543539bea38420d3c1a71bcd04e609c8dc2868f36a46e141af9b5236f20d0c16b08463ba20b5c16b06ee3b4a0b5c34702d606840d78e86868f0d1c75e416b869a05ac2088e4c869b0d2c2028e3686970d241a98e2286930cec1a68e0c86770cec1a58df68677069c1a48de8834f067c0d38dd2833f04e40cf8dbe8273062c09c8daa85832d4447942958a360dea09dc13b084d055e09d8d3502ae0cec6a6418b8276062c14a8d36825704ac16044639f4e3eca230cfa51f65117e7c38f9488bb3d540e2445b9e5e3d1222ccf2d1e89115e7978f4288ab3cb47a144459e0a3c6a220cedd1de510fe76f8ef288773b7c77a443983563b1a0aece4102b910c6721815c885f3864716442d9c2e38b2215ce191c5d002e0058dde8853002c6ee44279a6a062a09dc42702763432213cd091a4105de8038176835b40140bb41a5a00e402a0ced005201503b60768dc682d303b46e2400b81da002c6e4414b82d236b2076c427033a06b40d280ed029635d2213c1691b6110960b48dae82ef40240bb412f9ff604ba160cfe905810e667f2839882573efc09541c99f7607220e2cf63038906fe7b081be88473b3c1bbc3471d7106ae74681aa83533a2c0d441a39d12068a1a7ce8503410d1e0d78377069e) (ReplayFast.packedGroup 6 0x3fd43508ff6826b07941168134859b0b4416681168dc7091c1f941bb83762dca0c9c17b03251b866f082491bc516ee5ba8e071c2616ea36fcb7d08921a5c368cb7d0da20fc236ec6cb07411b6e2e48fa08db31044202c40506950146390805116e11a9e36686a68daf04cc69785a9033d062e0c581328d4737ec70786a28dab17e476c44f78be213da369c1130182122a368cc1106411b3e29883f2858f075c16385a28317062c2d446c394a6284a219c59b0a0a10ca138c26b04e21a0c5ba45db96f611d41c785da82db0c64123816c8ac32dc4021856080d312ac51680688d831e7c24746bd82de389471c46b980ea045a35bc56d0c351ace35983a28cef08ec0ea437196e20c640c284030b7e07a4023807505de0dc408b416f8cee05ba1a5c6770695065e33b8196886319dc218415d8cee05720b5c67702d5068633b81a08d6730fc1d046098f2a182222ec79514b6292a034c45d022d018e034806303d11a0e19c830482030404030803880df2dec1c7817100de0fba2d3ca5b05861a0c52044e38332169a01fc495007e122a1d2c6910d420e92219c4e30866136a358ca670e3e1f4a19bcedb066d083e5be89dd041d1abe0c2831909d6027c14246ad8f26243c48246ab830616bc2bf450787023c721bace2906ea0e4c283435f95320d7a32fc66b0d221124123865e8d5319f414246a78b4a2ee426346a59b9622246e646a38552389234ecee11dc6030c29a469b9212244c5c44699800a04622c3cb7b0b0e184403783d48b0f161c5bd46958632011a347ca5307ed1a2e77082e91dc51a265bb861d00ce0ec2341c79f02b119fe19e815116e22dcc18c81e6855f18fc60e82ae8cf72df454a863c8cef391c1958e4481db03b46dc8dc08ceb3be477b89e089e313c45bd40d38f3a123a065c0cb0231033e06780d3022919c64de841716ed00a6015802903d513b64c08c1f130911ee13f831104fa08ec23d44e189b613b42708b868cdb087c10d8b868ccf1d740a64661959230ec55f465d8d9a073418843cd96f6052430e838f181e0f5a14fc0f7063e0a7c184414382860f3232dc9e10799196618c865789d60c1a1f2c94b02860f92243c23b090d08a64968793045119560a8892d0ca71e4c48246519e763cf41c08f1d084d15f6055857c8c971cbc39683b08c8f0c6c07b83068c4f0344313463f8ec620243ec463d93ba10ba2a9c1030aa508b6112822d03fd18ee4f48a7b147d15f619e83fe89cb386c1668e1c885f2cbc1fe43f396fa19ac1f9442b885e10ac70d8e1d1c26381c5f58e0488bf294c4ee8a4a81a31f5406887d287fb2df40cd8c43074107160be83fc83573b844e78ee2805f15f40f481e3005e0bba0d1c1c508bd05be0b781a281db03b46ed41a9835213940d58ec88c5306a476245f983523b0a0dfcf53037d166e083862886570cac4928b708ab315642ae859a8bc71b3418d80f7039a121a23ec47f08f9153e28282810c7110f61dd843d0a9d15564eb85e289f711242fc418183022dc2104cb7b040e082427d8554898313045ba40f98d4203e211fc1b3047d11de295838d08ed0da62a08368865b14ac223838d06590d1e1a783468c73295c3ca8a448c6f2b742a5463596660e5a319c897033518c603283b08c5f2cbc5be421196fa2a84108462d80ca00e2315c1590745159e5be89d7166622442b346298212044a313c54b0231047607b811c8bc72ccc44885e28c4b14dc29c811287b7041c1ed461581f603fc089449d92b61272307c60f0c2a2e1a035c06b16e50dfe529837e8463372c1188dcc8c4724b4482461f93c2290452b461b94fe28fa30acee1083e3b8a307cee31dc2106c306c37316ed182e7708c011dc5107e4de841f16ed0fce5be817318120fca304ca7f0c0f295c525455196e207ac5cf81e8820b16f408285508bfb1e8c68381231a5e16a40748d1b031507060de81c1022517e64f0839e8bef023408b459b85de011e142804705150ee65ba8e050726383c712434596e21c7c1dc4337866e166a172c34516e50ad615a82e487a719bc32f408587de02141e9444381ee16c21b4c44306d20ea429f43759c560dd47028e0e8beb2ddc0aa8bf5057117ce48d85ec8b3b27742ce41458e26051225ec4bd09f204622f6ca5b0e3e1f522f5c9dd079b295c520423996e20c7c1e64237846e08e45c345e9817e0f6a2e4c5c91f21119e053876708cd179e45185e3968a2c822efc90f0eca1f4a2eec0030956045a2edc19507dd17460be82848b9f0c9c142441d8f42296c52040e5883a2e1a064c9850192039408c449b8bce126a17ec80905f90a2652d8a4280e70a1403982888aef023c08b406b80d61cc45bb437186e215da2c8c05300820a0a2b0c1c103c5157e3968482898729fc3d68a3e88bb049c08c4425966615820e8c55f1419061e0e8859109863bc47818eeb08b9052e0c38db916e62dc46d28221029637046ea434f830e10921a5c4e5069d068e27281a282a7061c0a9834b1c7506a627281a88873139421c45cd830e052a09cc153030e04e2076c18701d905ae0c384e502a605aa19dc18702a60cea1a4c18702a60d220d0c153030e13940d08efc869b061c0a9834c8b97054c0c3834b1c69067e0c38153033d062e0c381530315048e0c38153024504ae0e8812a839307440e4445f8986117a0dfc591037d))) (q (q (ReplayFast.packedGroup 6 0x7ec19880a30e7a3adc75f83371db610ec22289dd13a627845be82470642277c4ed867f1e3a3e64012854d0dc500965be824716e20c647f18e311c0a2dd47c481850dc619ac0d584910a7214dc2a385ff004a06242fe8fa90c1e18940c3803706a21c3c142454d8a9a06aa387c3930809154610c855089cf048c273833f1a5d06ae5b883190e1d001e0d580070c1d1d1e195831f0eca1bfa3a0c3bb09251c3e0c281e8807700ec24545858d3a049434542b18d960c6415844538776114a0bbc3270b0904be09781768343243c0d042a78f5a0a9a385cf3b037d19de19c867684af095c0df429f83860a7a37ec6291db11bee79e81be84b3096434544119d9a2ddc76084111daa3adc1ca872a835b1e54387419d833a06b22fecb7116e608846dc8da506220cea273c18b0bfa139c68d4311848e0c6430a83108df3299c38a85de8def048c0d746e99dde1a82370c4490d220fc21aec1b506b91abe6f88df906a61d02208c3510e561bf41b98ecd08210d2e6f88349080a1bb41a542c7858e0b142d145db8f321c2a29fce1b1c3a0b4c374445388a614fa007c013001e176a2c0c015001a1aba1f2c0b107c908a64888228887302942c044318f221b820e2c52d048607120d4c43103510696218843882bb057421c412f825e06920cec12f0339111637b84448d471bdc78b46a18dee3c52076c0ed0df5065e71f81968cbf375c37c463d8d422dea219c3ab086509c612482708bc71d1c5be432186422df214dc29b16f9172e4ee86088b8714a432f457d814a15f2279c63d16f909561248254895f08ec2f1447793be12ba0c9c539032510f6295843c84c309845bd443593c613ca1dcc43508ed033e35183b8818b031406743e182a22b0a0b9c66b02e50df61be83e08697172c1a542ad8b863ea204fc09f1e0d05be152803d0559054e0a9816e8cef0c6433b475196e206d4186818503f61a123a7c79b0f3e0452186c319048e0c323a6ca7b0c650f8e3b883e28a0719ac281474b85660d4a3a4ca5314911d1e59583a085ab29ec16a474594ae1e54382413b827606fa0a5c14b0df11bf677686fc8bab2df40ac85d48e6b2df439b83fc8e431cd424a46c396e20c7c0da82dd0a3917161c785c4891b015424645e992a628b43614581815a17a223cc581179215ea188c33f06210966093869c832706cc0c9405f96fa112436f847904b2017a176cda516e22dcc6dc82210e41062617681888cbf1b2c32f472f8e622b0c56f872e8e8713ac18845ab8ce616ac2bd474187720aa471247238e4607aa39fca5314811cf65be85290dc51cee53f856d08bd1ce639c860916ed1ce65bd861d16e51b8e3718b7c8563091c2a1854105611cde54f826b04f2056211bce3d032d012e5b8823700961c2239ac03f006617da399cdd50df11cc65618c57157d1b4e0b186d2885f2df454a842e8e5f14a4378429b8cde0a6a158c59b060d02ee05d82b0895f1d7c257472b9dd61bf2394c0a105051c963d8859c88031db42004721835e0aca126c24b049a044a38eca5307ed0136027804d12f917a63cd8142895f223c2c642379e623ccc38484af094e08da2e1c5c31f5503f607e85e88e3308ec20146d985660dda0d5cee11dc606ac4e58b8880d33cc479984b100d1108e36c842280d328c403447139dd61bf478846eb9dc2105c77145958b2a1bf2342cb71063206d42a844bd8e0e001425e43b99bf638141dc8e0f0dd519e671c816e8aef125401f85768cc700d4142433b9a3634bc2d4833a894b19e45c3449387120f8205ac4a5016a124a04cc68501321252190c6850cc60c822e2c03f03ad0d361a6834a86bb0c64123835c8b87170c2e2811687332df431283f284af3c4c792865107323cea0c9c257032518ce5298a4a8c370e5475b45d98822108a2ebc0f70f62186a2eacb7d166618ca2e9c1590645171e592839687f31c6440583f88aaf2dcc2e385d30bae17642ea855716f50ca619481148453228c114432982360ca2388cb710e3e2b7406b470b91421c2a32dc4490cb51c3e53f8a468e1b09244518319060d1c2e3bc866686bb0cfc1ae45a584761692384c4b1022e12ae79884ab1e6516567668b771d823b542ca45a193a616822eecf311e6612c42ee82e284f31d7413c47079c360b3470e470594f6292a381c12502311c060c281a68dff1e7c38a87d2862b0c54198830c8dc31cb4247467593a629dc5234399853a3c1a147c399051d07964e98a7b0c71069e3408b2f0af1061e33a81e5030d04ce3708133034d108e33a842282a704cc3708152888b19d422242998cea0a6209cc13302710cee09986e106750d2609986e106910d3609986e10699172e09986e10b95067e099819e824704cc09142b38dc20aca005c6e1001637bc701412f83ca04ba147c1e5051d1bf633a8f008df71b846f646f98dc237aa37bc6751e051bd605a809707b51bce340866b03350f7e52b87a1148105ee0bd83de8de3061433585788b43295c3d085a083431e84482416b8dc219d4099816b084608b40d046ef88fe155c5bd46ed85523812375ce271be20dda236cb7d13ba11b2374c2c9170d128639384a086f70dec0b746a982fa1aa2288c51100111b9e5ba8199036d182e30586e596fa277431a460b96fa27741cb8681030a0a122d9c6910d3e16cc5be422d9d96182c76641e596f6) (ReplayFast.packedGroup 6 0x2dc40c28a5709822b7c2ac86b1051513065b881e90d5e2dec340850f09c213045b9439b873a2dca142c2850baa0e6c3f1866684bb00a412e80330ae51ae6340850e8d631a04287873907a90a2e5b88047051611e408b895d00ea1c8c4be46af808e01da349c72516f90bae1c482ea8a6b2dcc5be84cf16ee08a41ce8b74899f277452b82a685ef295c53d8a4a82e70c0c17c80f70f5e167439f89e102e508e65b8832705ee133c11c40c181822dd21b5c36b0925077e34881de85271a441494499832a0982244c4eb0c8d085624c891b0eca30c424440f381e6011429a421396e6084c5d282148d07148438182268b1f091c2c746239146188a32ec9f113e60cf45604655826e216c5b98339061d194e0c781168ca329fc22e463582b22df2316c3190e85167e2cf81168bff09242ff4603863613ac18745ff8c9e0e8a1b7c14703320dba2fecb7d0a621b2437145f5953e056439680d28bdf1a7c369452f94fe117a0fec3270a5d05860fe81608bdb2dd40108019047606422f0c6ab17e20b4a0b9c17316f913e615484f916e9176e335824708050d66335835916f9173e56f860285570aac5bb4311836a0c422ddc9d30e89157e45186548a6b004429a40cd819a2dc2061c0c316ed15365298746868b274c3a640b181620d12069c0a501a50d4630e8350859b0b345bb44c78dc22df21d4c59b03c90d8e1d4836288a727cc2a640f5878203d206dc8ed01b50f962a08452878f27642ed43c581560f92040c01d0032089a03ec023003e089a02fc23b00be2dcc26b8b7b0d3e066404086df16f6073c0da8b7115ba0f345608583057a2ddc03e83c5023e16f21e2c33d154205642b6855e810308ec26b86df09b22dcc11d84d70d062dec0cc869f14a6277415383cd16ed01f603e808107dd017e5b984d709b20f141e384c7078e0f1426b805f0b75131e12884c68b9b2dec34f82dc8b770efc5bb8a7f0f5a117a03bc57f00ee07a2016c3b3005a0ec21dec3bd16f9162e0c1828a837f19440df458783ae0902015c21300561ae2120cb7704822e941d94573806207aa14fc6cd053d09ee5b88add0e3e09ea1a2cb71067a2b741a240778b7e01da0fec3bf16ed037e02e81fc81bb037406f8980868b20bc1a2424d8a4e1b341df824c81a70544069402b842600ac0ad41e18f5a29fc05e417796e20c9c0c2817717aa0782106cbd50419158e5bb861d00ce14fc34445578502141451f43ad965e12ea1b1c38b06c505865bb850502c106b61d681ad16ed13d642d84f485d72ddc14082eb174a0902284c2810a12290a2a6c8a70b19152e52d856289372dec24d81168a8f2dec1c78586873f27741cf40898112020c2b944c196f6086410e8471070e130229fcbfb079514f64ad8ad512f90c7e195831f0fa514e60da8b728a6b16f431642c996e606d416443759bf216ec70a83748a3b04542b6848289cf07340da84c516e102fe5bb838f0a0a1a2405f84ee89c3141426dc38f007d13062bb82da89772df44ee819a893b2b5c56043c396ea24b4260422f81361022113cdcb1b9a2dcc1178226877b228c1d142d594b627a416a437f848a16c21bdc2490b6105de0bb8b7086932dec24082da85671aec3628b8682a7062c1a78dc10e6606bc15986af1be20d240a986ed06f509362f8858a8197032c1df87a10b3a2df429880cb077a0f0c1df87a10b3a2df41bf89e10bc2093224dc2ef070a0f52244ca670e3e1f4220cc50500ba01940b1857685a7060c2d7857a8557122416982aa88231d74358440f94e60b5a186c9cb0619032e5bd8527073a032c5be822916e910260c285ce880f14fc20980e486af108429a433793a61c12065c33712221e840e6885b14ae14c430b86c906ae179456f85ef01950cde3648531066e1b8c4ee868e866f112412386c7063614c40e680f70cba126c19883410a0a14f42704301925a228c19b42a5888e1d02060c0c105490b4e2048300858f102420782c6859319b410940e59c36387416987070592106407243eb866212ea163c24b058d0c061c183b281af1c5c25940c38e56104437580c30e0e1012065c6b10e3e17b43b180d70602152c065424d849a05ca1f3ca6709390d4634f838f09c50d2e533871f12f90cee0ca8162866f24443294227844e045a15cc05d05710c863d68a7b08bd0b3e5be88970c690b2e08b81d700ba101a125c2cf0596045a11fc24b047d01be5bd869100dd0c364e78b8885db0f9c1f58c4116e90a965ba869303320a92007cb7b0d22003a0a7cb7b031e16bc0a742ab85560b3602e840f0be906a628284da831338940cb40db91d21a64166402583521ce40c48adf09e2009456480db13be054456142df8e36202c3ea42858f3a1be20c4c4f1004a1ce44ed81a913be05445b88189050a0b7c378428593b6277c0a8873084671dec1f441a996e6184c5bd418996fa277439c402596e62dc40128b7b0c261cbc5be89dd0e71061e00d8019003a1472067ceef0889028e68d8d2f067616a4202839306950096012873913ba2df45f489e10cd62dec01bcb7d0a521a44119402596e6155c7db873913b6277c4ee8b7d048e19fc012873913ba2df43a88b72804b00947a38109020e0e62012ce3116e208846d284e7068e1ccc5ba8e050b9a03b46ff8e1306ea08dc17680cf0cf218a4005842b035227745be81b5061a)) (q (ReplayFast.packedGroup 6 0x4ce1a3813281e70034079436b8b320daa1a3c13f068d05162e0814483632dec30e85de80db01b40d8413982721cca2fcc29908ad096e12d81208b8b2774304451392ba15ea27dc7a110b6033205cc51300ce02e2271c5270d3e0e1c2d684e28863045c1c38430890b06540a44145822a12140a240c1801e2dec5ba839d0672094c2a085450182044a25dc5210d4a19a2116cf1d04591266177835088d30a0428280bc845b11a41168f2888ab3c7422c84551e520a747838536845b17e411685fe870715ac012437380de171202cc05905450dae7658b770dfa0dca0d0cb7b03422df4294869109f619ac1fa41a186d60c7c0d0437187060dc21b5c59f16ed09765bd852d093106865ba81a104ba2a7c1b5425d912e2ccc25d85c316f506865ba8897125a1ab40d0886104b91a26224844d07f9171e5bb861d0b8d1a165bd83870b5a0f5a341ce1d092e386a33cc02300421832059c0b3016e1a2a00cc019003618321b9c3730dd119a634c82268a7f2ddc140853f0851181e3d68556837b06f45bb41a19126217c0d045df829e126a2ccc6fd08b514de75f8598863f2dec34f831e82b7066430e815a89eb0efc27a41738a6e05ca2ccc5df0cd10bb60a382ec8ac72ddc1c785130ac50a9e52d825f054d021e043857a88b71ba42cc860687033b0476685951daa3c442ff8f2b08b6068c79f8f4107023c7479244cb90be2b02142c281099628fa106cb71041a0a12182c27f125a0c1227ec0e909f9138e30984e289b71a4426d460d8d3a183233acb7d13da16d2222c0cf045a1112334c6e90c0e08b61168ed482ab05545fe83ca8ccf3c1c4ff465f81e6044a280c22b0229129614085051491102e5bb840b0a020eca172cb77002e005427782e4831719cc252413f8316197c6dc813e82b7056c5b94647880a089c36c46398e961af41a9861b8552186a31bca73149e292a314c1b50ced12a623884a3095219b214dcb7d0d220a6a313c1d90aa5186e70286d88c3315fc5f8857a863f0c7c5bd41238246197c6dc86f6827316cc09c46079de21a822ffcef10d45111677884448bf33bbc35145df8c523b6a0d7c5f9035d065e713819686a7389c33c40ed81da37f2005c0ed001504ce099835286ef04cc1bb4347826637ea0c5c18b068d0d3e0c5834e8247048c1a34535836a14d2267cbd116ee057c0ca84ee876b133c5be4317862e2dea1d7c3b516f90eb61d68b7c83c710dc0f1435b88920d6a0d9c6cf16f903ce1d780f2824306cc09045d58d662df207ec44b01f909e64f28278825b09fc063812d100d034e23f85fe816302ac06940ad815a02c22e3cb770756057a2dfcadd1581040602281cb076e04022d9c123069d15e6396857c863f06641e6406391b6018a12cca3104b1099618c826482430654090427b94ce1c5418f40d196e2034413d83dd0231022e03b808b0af10ad6010801906360ad4050823b0519167e3d6852e862f1a4418b45878892077a2b9cb7d02b2083a068c71f01a1002630c80088ab3051c0a441bd8c3a057a0bcc9d7084900a65b88319037a05e4014455396fa19ac01b4279914e09e229ac33f0c5913fe29d86c909b103f600a801301f91366123829289ab1b3432344cf968a09ac1d142eb85d62dda260c4f100d626ac0af449791d20aec5ba4293886e0a4a106ca6707b9056e106815a88833b345bb81af0882186c2fc415f96ee14140af409389d6024a119cb45046511b60dc85f10ddd10fe1fd8b7a887706d411a43b5967e171a17cc6cd0aa50b965bb850d05f106365b981b503190aae5bb8505055506b61da81ac828721840a1401f803e0b920edc01700222df42a081da886315dc1ea423f8a8608fa0d7c43b087e08b476c413f831606ba05cc13f017204f220ec9d30c0d0fce6e0873286e32ddc010802306e10fc64f0844907ed0f8e1c38b7a87bb1c7c31b400f96f6187400740cd96e22b7406643d394ae19d21e4ce131c510e96016857687370f7475b40cd94b61c7c38880cd0c4d0b965b9802305ca063c5b88229036d0c06242830086fb1a9434143718a0a0b821b6cb7d098e1a441f88a5713c229121b5c90f0abe1d6c22941539b722dcc5b88da502a50d6e4f086388607277452b8a4485ff16cc1d242938d220f4a109c29316f9023e04782ca831b063410c821285f32ddc1c5868885732dc438f83c883af2ddc0eb861d0572167a17bc023003e2dc40bf84710d09018e3b1806285171a0402341538442054a028c05105160424083848116f50b865bb83ab0b0d06de01581b6851701441458b7d0a522dea145c7af0b3908ae533822a850b033408c425d84be1072028c05109b22dec12e805109b21ebc2ce425d96fa0c0c17c87af0d22187c1f841e38cd2077a0bdc861086105ce1b682a481130d9c1be40639012289c1f1405185f20144031830309aa13fc3488b7a80c70c0c17c872507e501465be84cf16ee01445be88a307362dd2028cb7d0f5e05cc52b89dd0d26292c26a810702120bdc2678b770a9e14d45b8818505fe0be4170846d01122dc40c2860106d6078c2df811300a205ec2ef806316f60d6c1b881170d02143c2704089850a2dec1c7825d05162dec4ee80210b5a13045bd85ad16e2277456f80890d622dea044c47912ba022419a869f092e1cdc5ba44c1805e15fc35c808885172dec1c789dd0a9e) (ReplayFast.packedGroup 6 0x8dc22086d501460adc5bb85c3071e18a45ba8279063209340c28a670c3a1c7c56e822b067a030c35d82550f220d5424784b7098a2574035847f0b560a940aa84eb0836107c18740c38c522dd413c833d056e2ddc282838f0c3a0c2432c827107761e44325848e8147369436b83770c72030c75f80cf045a11540d18b7316ee2dec15b82351a3638c475b86291c0a37c42d48d2f024637e47078377018608842e18b75049a3edc13b8f891b72028c12b8459025604bc14781c91f5e3e6c36d43b58d761b140e281630a0a170c1c78319030a09ac165863d0aca122c01f84a905de06c40d583490a920914331430f87d60c3a12ac27902b2131211ac2e509d60e5203ec5a91a360d3c6f8831d1d6e38c40ae8b7316ee10ec5bd82771d9a3e240768b711b4604fc6fc8375046e110436a83451e3a170c05d84450d9a3edc7cd831f16ea381413c8e0f00fa2dc438f8add04560b9412a823502b101f669783b506ee3afc06780c308aa08b40d18461025604bc14781c91f5e1b6c12b8db900f9111615b8b770a0a170c1c78b710e3e2b74115861d04fa0ce45ba8279067a09c43c88483041a192c19583bb0cad09c65bb827102b20c8c31e83cd040e058412a40bb838a0adc0b18b770a0a170c1c7871f15ba08ac533861d0f2e041c2cd82af09de066c24983b312ba0d544c182e9024e0d5c05d803f16ea18f413582ca846b2dc438f8add0456046c275820d065608d221dc9dd0d1d10465b8818507f30c640da81ea856f2ddc30e80650782057a05dc69f04760ce40cc82b701750f165b8891109f50ed66f88da3027e37e45b88133033e0f1216fc2df093e0cac1da43c58d7a12b46f886390d7a13e425d43b58ece140a1a9c7950b390d163ca834482d729ec14440d196e224443c982df01a101f675b8ecd16ee028c040807d0a421a9425e85850845028e6978ecd014605aa106ca6716e21c7c131875d0ec60cf410640c39d9a0d4c29180c287630fe408c439d9e4a0064389420d96e22b74388820c832f37c40cb4395863210ea0cbc74b032d0e065bb83ab04820b84163858a86c32df453f835b006d0d2e0ac879f0bd50c76076842a8417275c13c820a85b72df433582470d961e5430f803685b3189c5be42bd93ba169a0b5cd1b02d509663cd841084233c74788822d0421071e18e85a282d737c42ec867900321c1c0b5419d8dd2116c33c80190e0e1af20b5c5a902d504e675f8f071d9a3c747c48595070208b409c4035806a122a09ccb7b04ee3e6c7c48f071e223c940e38f311e6612c412c819d02721c2c2ec8df1096212ac15e8646819f033c22283950b2d0b2e13c85d2857b1a0c27285dc832f062430d819684bb0cb408942119e4a16620e3cf89038d082e0ac83b484032b741a541c788ae068c38581c6823b2c4c2d3402b80560c7c100402b96ee0a8410081a1005606d433b404380860472100c20b078a2dd42b38b7d112208441078a9f154211dc2b6857308d2167408d8b7b079a063c23f838f05b60f145be81950c3a058c20c803f0d86080438b8a5302aa171c1ab84b684ab2b7419e8ac084230f145ba8b7d112218f4372406d80da2dea105cb77078a2df45ba8891041e2a7c550873a80b3087419f8058840b19cc1594201953e2a841028158838f3e6c5bd8f8904ee0672015c1c700560c7c5ba402b878a2df4015847f1122083a0e3c3c516e200ac5bd8b7708fe2b745be85270cba19420cdc52d0c3a1204277863080570f145be802b13ba1a3a06bc25d022500ae1e280d7073a2dd42b38b7d11222dec30e8525071e14145998b7100562b740cd89dd0a1e05241ea81950832133c1e5811f089615cc2bb8717084212ca0cdc3c516fa066c54f8aa10e75066e1e280d7073a2dd45be8891041d035e0cd81a101ee035c19c820a83370f145be8b7511222ddc4ee820f04222a7c39d402b878a2df45bd8b330056141407983ab073a0e3c30e8b750a4a22442b3819b078a2df41ce8b7511220b7431e86e483370b2c04a84e113ba143a04acb7b089a058c287848480570f145be802b153e2a841e28b7d16ee1cea042c0f709d6044c0b180948057068407b80d716e20f145be8b3313ba083c2ea83fd04920dec12a863d16ea1a9c16c8b7b03322df45998b7b0336092437383610cc213c4042802a81af072c0e381cf039a2dc41e28b7d15ba16fc56182bd154213c45bd85250b920e741c78b7511222ccc4ee8a530ace143c25282010e760ec41e58bfb0d1e11dc0b184e102b20d5c06b45c996e22b740e781cd078a2df42df8aa1057a2ddc39d45c18ada0d122ccc70b03460672288c28f025d0f161e2852916f50f161e286cb0a2227743474511878a2dec5f48a5307e2154a1e2c1a10dc627742c7868e83ff188428840b9867e02e209ac3c50989037e09a80df03fd14461a085108b2703a411a42918fe21fdc148453f9f6e0722144c7950511118e49589331711081619e872d0a390806100820507dd109e23f85290b6904e6218842703461bec0ce40b39e4a02cc38941238246164c09c419d88c21b6c0958faf033a072414744598b92118a218cf2908b110b67948f408017002c216442b801610aa095cfe102550a3e7f0828e829b1d9c0a642bf88622dea060c0c116e5056e53f853e8223056c5b9410d822204344e588e3057e0ba21b8c37116ed)))) (q (q (q (ReplayFast.packedGroup 6 0x2b662c8396812b00dc04a8b7d06a5025601a8037003e2dcc3148b750cf5006633c8018806b00dc01a82d516f900d601b8b7d016a2ddc01a8095016a033201ac65113e200d405640cd96ee0a843148b72816b02d404a40c396e61a7c0cc84e302de06da05ac31f16e500c610a8030812b00dc04a8b7d16ee172a04ac037012a2dd45b887950be6203c4068a5b0e3e246c0618b7d02622b7405a80cd106a2a7c4f882b90baa21fc1364095812a085205ac7950a96296c05a4095806e2dd45b9803196fa06d444889dd1666083c2e583530dca153c39b847f16f618f408d854d071e18740a4814f012a075401f849b03ea081c248803102a9036e5bd838f0c3a0f5a05ac71f12360f7405a403781b600dc5bb82a0815b2dc4056832881b7170c5bd40d196e2246c38f8a5b01861d9437f80d080b306d402c40799e3a0a7409d403780f200dc0d08b7280f3299c01b876500f22dc448d82590dfe034203cc0db01c2036c365803700f2112434b80f902e611bc2cd80de81f31b2c53389dd084a037c08381090c4a0a942cd819316e503862ce879481bf0c2c19c8b7281b7036c5bd82da81b701e434b86d10cb61e5203cc03700f206845b94079806e01e45b8891b14ce1d9412c86ff01a101e65ba803701b6037c5b98555023a1b2c4ee8b7b15422a7c5338765036a0484173873704f60c1c1d4807902f20f9206fc0db13ba00dc599876516f61a4429487950b3a196c365856f0b0e078c33285b7094e2dcc5bd838f036a0c540ff815681b71e5406d86cb14ce29044f0855316f5036e3ca865b0da21a445bd40d196e202b438f8add0a0103365b8833d0199030e3ad8268816b04643b0826280f310f4090859a806f00dc00f80c3016a0c6403c82db16f500de0708a5b16e600dc5bb8266806f2dec070801f01a2036c0618169016a09d421b82890d22296c0da838f092a16e406383f70d7e1ad401b8645162a2c3c037831701be0dba01bc4370cde00da06fc27f01bd038636580c281b711fc54a829b16f503460b586cb01872dec2e180c2819f125c28d40c3803e030c5bd87a115aa196c23e80cf0426132c5608142819f1e842ce40c3816a14e406180b504ca04240838399003e2a540618ad5016a0c6403c8b7b09fe0a4c56081bb056101e603c87670a05030e061873d16f5030e061801f15aa02d454a8ac10376099439240c3836602d40b687970b3902d600f8b7107cd007e05a8b7d048e02d45be8b7b0cd6007c1b040bb89460e9a00cc0190496183a05ac01f0b95027e0bd8035054e17d4265409784662dd201ac9f30ca1007e5b98b7b003e00d45bb8b7d048e0714335861d071e0b6401b806502b60d6a01acb77003e027c1d58b7316f618740e285bb071e0cb428282b702c60b34205824109d6044c20680970d8a1aec16386f505c20bbc0c78183079e00d41118204812f2ddc0e2832d056e0e3c1d585050482166c0b183d9035100d65bb8505071e071415b8163065a13ac08986f505c2060c1d58241058e0e0404b82870d0e00d2058cb77071e153c1d940a38212166c0ee8362813f277434740978626071a00fc01f16f60b6c39e401f96e62ddc00f805d16f618741a9838f02aa10840188033082201f638f84b4803f2dec00f873d05b5007e5bd8b7316ee10ec00f81b503962f645b882d500fa08a45b98b7b038a10ec16a801f03962ddc282838f036a2dc438f8add045607340e78a670c3a02ec12a879101c20ffc250864b096e0abc2ba820d00d604641dd84ef08fe0cac0aa812709d607b420d841f06ae079c15980970a2d01f6282838f038a2dd42f685ef0a56126200fc43b16f62dcc0e28b7701460e3c28282b702c6048c5b98b7b038a10ec0518b7700fa0adc0b180c30632061428285c304f208a4451809f05f61b1435d82f1019e0adc0b18b770a0a0e3c30e80b100d6192c00f82a302aa13bc10f821b0e4202d434380db022d033e0ac83b5059600044f1843502261bcc33180f8813f3adc68d834f1be20c74076807d16e62ddc21d8b7b038a028c1148da5027e0dd40d28df90b860c7c7028f9b114616a402882b702c6030c1268fb706320884282838f0c3a09dc7668f89013e0b9429a409f9a5e1b5c0cb84410daa027c5bb838f0c3a18f42b283cd007e063c0d881170a560234068862c813f0c8c165847f01621494393864b1b72054c38484bd077613bc75f80cf08aa0d3427585950422027c305412396ea08ec19c85ef032214ac1dd808881b7104c33640d1840e0f2a061ca6701a1028e5b98b7700fa030c091879313ae2dcc5bb8a6716f6228c2138b450ef624b41ac80a30632061411d8719008e0a5c0d840a387d2036c0518a9f0ce9036e13c855f121624b43bd8b4511461e4c4eb8a670786085c1f480a30b6a082c1d78aa101621c540b387270c7e210406d82c111e1048e18f8b748187299c06840a3848e176c16f80da80fb2dcc5bb843b16f63adc7668f891a360d3c6f8831d01da38c40ae85a900fa08843148e05068a3c7415b80a308762dec5b981c5068a0adc0b18b770a0a170c1c7807d0c5238141268fb7044216a468d834f1be20c7475b8e3102ba3b340768103020e2f042cd80bb1a5e13bc0cd843d011236940918133068e067c1bb8f070e0e0dd40c4863906d6101422086d5019e04e2051c2351a5e048c6fc83751c1e) (ReplayFast.packedGroup 6 0x60c004809f0af5000e004802b063602dc5808b0b16f62d142e58b77071e025431e8003022e028402d850509c2111c02b828d09d6046c39a405b96161a3a02bc03d0919000e585868f00062dec2e58b77071e1414016861d16e5000e0048b7b0b962ddc001809b00b613bc0e28b7280072dec2e58b770006016c03f844b0782044c0e28b728007015c004802b06362a7c55080b716022c2c23f8b7b168a172c5bb838f012a310c31e856d050a1594245803f018e045c001805b01ee135c02f83c1077613ac22e85e9064a1cd414680cf16e619fc36085590521015e02b8b0b001200ac33e80a70636028c54f85cb16ee296c03583f709de047c122858116e20c042218b7280d7296c26b83f680af0024015831b014e028c58585cb16f60ee402b811b02b209e202bc4eb022607f408f8b7102b215f452d806b07ee06f45b9402780ae009c0b140b796e611fc31e82dc816b08ec32a40b396f6138432980da8163012410e80d0804b002401581b50636040c078822f08e2147c11c85490ad6009429240ad8af21cda03ac0750505028e12186a88017002c21583931be203b204fc95d08cd02660dd818716e50256587868f0b862dea031c0ad0a463c74031402b80562dca047cadf15ba1582032ca7b0f2a1072031c063016e0192045cb7b1f3609dc007406f8696295c161406995ba2b0a032cf1d1e0e1324216839d00d1018e78385370a463c1c264842d01660b8a02ec5f1030a022c27b405b93ba1c7200cc2c50031016608a833d094100d60e2825c8063091c34a401f9c0e2dd4154800a801f1b6c22c80fb01fe1442004c00916ea00c45bd8795001e094c0608b7714fe14a41b6809e801f002401880c116ee172a004cb7b001e0024018824703c5003e00780650f2a18ec0078b7b0062019432486450c8200d45b980bd0c3a053c1c782890502056c26d805d057d003e0188009006a2dec36580bd06d2003c2a18432801f00c4365800909b22dea004c06513ba1a3c0188009003e01945bd852913ba00d45b980b500de018c0078b710eca2ccc3ca8a5701c6016a007c065006a00c45bd80090a5201bc00f86cb012a06d412d80a304c90026032800900b22dcc01a803113ba295c0d6879516f614ec30981e50b960c0c0588b7705021a44007837280b3041c0048b7300622dec01a80650a7601bc2e58b768013019402c8109001101663ca85ea801304140188065021a19343228b7b0a82150c2cd864f0c862cbc4ee856f011e172c5bd838f0a0a122c0638035075606a427484df00ca00c43ca84e1152a01645b9861d0012171c0eb806b024e063c17e80db100e04b404c83050592073c24e8b70821b01940868b73006a0414018810700dd04363ca85ea80b7246c02d83b0820f1e5408341098f2a041e52b8336820b01942e58b7680130d04346850b001101be224806e80cb2dec032873c811f256451681d080cb2dcc0188be916f602f42a9800f8062003c5bd861d071e00d41ad81d900ca056a037cb7b0c3a14141c7869102e201bc30e83ab0ade138404741038896091437a40ff9f5e14fa07dcfb7025503e614c843081c31cac78940df8d022aac28940d187f22dc2066c15516ed030e087810c816b2ddc05a85ca817b02d45bb85ca816b00c45bd879516ee29fc39e809f8d9602f204acb3313ba0f1c48785e7153e157a02cc05916f600d42b18b7280b30254018866b16f6016412385c30e7a077c2f5844f08a204145b9409580621b2c52b826680b300c45bd80590b860e7a02cc05910b600c45bd8095013e1e841ef801f017a196c123843913b602d4398835f134a051205ac6c9042502565bd8031048e1b2c29484c680b302540618a5716e600d40188b710632091c5bd8691072a08fc17b80b501fe03ec30a85090cb611d4266838d00b215da061c03101861b2c0f040c380621e8432d824701862dec3488b7102ea076c2a1831116e5030e1cf8b7100620d745b9409596e200c42d08095048e0e545b9409f83422dca04ac1030f2e0f4a02dc89111b20592018c03105aa2df2018c0310f2602545b980310342007c5be8b2f16f600d454a82ff00b62dd419c823b0b96017c5bb861d055502562f58b7c80b700c45b981a1003e2df454a84f280770adc089403196e600c45ba831f16ee2df42e540318062007c33d403180622ddc5be85ca80632dcc5be803111220c7c5ba403196e60c7c5ba805b042a2dc401d8030806b00d4123809516ee2df42e24095813e034404a405b80b62df204fc095006a09245b980c304a62df459980cd13ae0e5c31e8b7b013e18740cc838b0a560fba066c0c3006a2dec5f3818d04a62df41278b73013e044434f838f06a610642958350818700d41238095006a09245be805b012a2dd401d803480b70af4107403b8ace14145be8b3316e6092410789dd08fe2a7c5508b7b0e9e18741c7850f0c6614941f783d500b610642e58429099e134401d40b58f2e1e8410140ad9e3a0a74264409f97ce15141284095803e00d4123823b0cf62dd201bcb7d015a0e8a01ac035006e06845b94037806e2df401a8095003e2b5404f8037003e2dcc5be8a9509e60c7c5ba409f96ee027a04acb73006a068401a8095006e2df4451801f152a0eb204acb7316f6184c5ba809503720ce40614095878a00d601a801f012a2dc438f8a5b0a79)) (q (ReplayFast.packedGroup 6 0x15fc2d680db14a62574004831b022204845bb80d116e603d40da892d0246009402e8076804b2ddc5ba823d0a0a0284141802500aa00f41688447012f025c1fd405d95ba017206dcb7b02422ddc5ba823d0006038c1cb86810012044419680db16e5032e5b98b75024204445bd82b7021a2dd40018009014e04845bb811116f610f411e831b16e213ac3054037822200dc5b8812116ee2dcc06540db838a034432f4045825200ac022409381de005404940bd848e02f2020c02b01b500e602080388133216c04c402580560092098c31b0a3d00c60158030825f000c1de412d848a0f6a00fc02b0805002e005801e8257074c26a402b80560022094c9dd16f9027604e8b7c80bf017c5be400380062df2056c0ad16f9025e04b8b7c811b02342a940d381a62df2091c62316f904862978b7c823b1c045be411b8e762df208cc5cb16f904560d38b7c822316745be410f88be2df2086c22916f9042621a8b7c820f02341fa410584d62df207fca9f16f903f65848b7c81f72cac5be40f1914a2df2072c8a716f9038e4ee8b7c81bb2a845be40db823e1dd40a6802481a300240158245045d033e1b382f2816f2dd4496877507d102d65b8847101a102ce5b8804902ed02c65bd85250d562b7c2b8408d81622774046868e816327743d6808f0e7d02a656e8354814b02940388a7f08bd02960478b7c80e301c412480a516ea02a44518b7d0d8e06ca054c07104921ec436685b116e5029603882490f5a1a9c5b9407180e22dd42578b7280e301c431e800316fa1b1c224853102e9027e23281be812318ac5be4071811e2df451e83a315422a7c2b64037811e2df44ee80370012070c26a8243048a11ac0478b7d053e2dd400186cd01ee1c341d1846d16e500de01b8b7280bb21b44be4037806e023c5be4037806e2dd42578008806f1eb401b80cb0a5e2dda01bc03f1146000c4ee808f006e06141cb868100e211fc04f809100120c9c0dc805d014200d42cf8055007a2ddc303843e813f00244f084d109a611242368071095e2dd2048c321011e2df2040c0b116e101fe0a584b880eb09fc496860280a7026c07e4005800a2dca028c02b017a0e843408408808b02f414583a0806b0a3401a828280870c6425f804302c500e60298591051a00d63408249072d00165bd8035000a017a01acb7d048e294c1f88552800b00241108b71007e023c5be89dd000a02940578035056a2dd43d388a700a20ebc595809f0c6500d6002808f16fa00e4022822116e2089c25d87590b7e11fc2e68b7508a500160228039011e2df41108b71000a05642df4005807201141108b710b7e046c5bd81c502c600fc5bd81c508fe046c01c800901ee0c6c1108b710d4a372c0408005006a088456e8b70800b044c275809b07b60a34063803d044e0bbc0028add00fe160c2e683e305ba098406080cf0c7a0bb43014035811e2df45bd801508fe046c05580a904422dc401a8a5306aa25741528b770e7500e60478b7d007208845b8885d02b2002418d80f7016a2dd454f826b10ae097c0288b25165615b404f858d13fa292a01cc08f16fa0114004831b04422dc407b80b516ea000c42b885d04be37344338865026e216c6e5833301220d0c1d186bb015e000412486610166075427885e3164a02dc01c81c516f500e60048039007e0c6c06d8dcb03ea13c4004822116e208c46e68039010a089c1b88aed0d0a0b5c094807481b7145408940b7896602dc4c58134819f07bc0f983d0818307d40fd83d0817b2df4124823b0646000c5ba40b795ba2ddc21a84b307220374066841706f902ce0f881f903a9028e15b816280a3000c028409f9b9a372c540840e813b228c0018396812b0c6c2c9405184d60e5a022c04513ba17f2022c009008a073418d8051008a07341108b711b9602545bb809d01ee032c5bd827d03f2058204ec09516ee01141108b71013a1ec439f409d813e02745508a9f0ada1cfa04fcb7d048e027a028cb750b4a0144243409f819616c204ec09d012a2ddc022822116e2024412385b1019502763d8873e81232df40018090812b011404a8045011e03dc5be800301222a8454f873a812b175c04a8b7d000602445508a9f0d6d02562eb8247098616c2048c3a300e20dea022c6cd0d922df402f403981ee0edc02281cb0071023e2e18b7a811b00242c78b7280ff0aec0678b7480f7031c06783e880eb01ec048809d170d01c65be8003077901ae18d808e80bf2774347405796fa228c00189dd006d00fe0158008804f01c403a400380062774347402589d61744089401b880e105407240038b962ddc5a2850500062dec1c780090c7a009c02b8565007e00ac00d805f001a005408f824516e618741e6806b00fe2dc401286c3045e06d40468549019a07dc0d5407f85c203dc5bb8add09ea13142ba8603040e1c7c4a583cb06ae260202fc0570b962d1431e805f16e5006e31e8b7b168a172c5bb80570036008c2d780b316e501ae120802d0bed017e5bd8b77079a06540c7861d0a0a0e3c02f84ef0749015e2e5863d16e62ddc5bd82b706760f32013c6cd168a18f42e58b770a0a2dec30885270a8e0efc1c783d5074a000c3448b330d0205842c48027005a126c00485e50aba0c6c02b872880bf2dec5bb838f056e0d22001c47f0b962ddc31e8003029e2dca02dcb7b0b5e) (ReplayFast.packedGroup 6 0xac5ba8183003a011c18d801108fe14b429580630d0201cc04d811300d62dcc2ba80948023004400b802700ee2dd40368b7b0b5e011c018868100c602b40628b730042063c56e858304c100c6004802b002e009c1248b7500da0c6c023807300b601440588b72804f2dd40088047000601bc020401180222dca011c09b00e5004600b804716ea02040c18011011e02745bd847f0d0216bc018857f15be160c29240118012004412280528023002401582f9002e2dd4023808103060cfc01180e90636000c0138009002e2dd402380810306000c01e801105f2005c0da81cf16e20d942788b7b0b5e063c2408260807b0254124808d00b22dec34080210b5e186406f8200804f16f404a84fd0c06092404686bb0202018402c8b7b0d0216bc2bf82d304e6089410c80270b9e029c302829506f100be004802f088e0d8a00bc00901d2011c0508b7716e60cfc033803d002e2dec03e81c5028204f405f805e80fb2dd4023808116ee2dec010861d070a0f2c338807c807b011c01e8a5707ed00f601e8b7301422ddc28683ab03ae2dea01ec00916e6028401e8b768113111c0444017850214343a440138012004c00b8243025501e6070809f00f23c1a01aca5b07ed00763d08035003902ce01a80dc815b00d407f4045806a011204ec0350139017e01a805e812300d40484003806a000a050c0350b8a2df204cc035015901be01a806f16f9022e01a808a801f00d40074097806a0eba047c035025d023601a80d2810f00d40904083806a046a040c035085d01ee01a811880ef00d4088406d806a19ea031c03507f9017601a810880b300d41cb4057806a041202ac0350c69014601a80fc809f00d407d404d806a03c2025c0350479012601a80e4808f00d40714043806a18ba020c3a3006b00d45bd403f833a03e200cc0190c1900c642d8030807b03a405c40399e3a1c2426440299e3a018c2648eb7073600a4025403781f2141c2fc403594a61a443358529020e0fc2018c02116e500be0e2865e80532dc40bf8550804300242398b71030a02040178a53006e19ac294824700620084177847912ba25f40148034806f00bc01287a1022100d600487bd148100be012808f003a1eb2012c025011e091c52983f700532784046402580be2dc4004802516ee00fc3148b750006061409481c5064e00a40508045006a03fc06e8055007a17042b6855701460fea014cb710c522dd40018009004a2ddc07a802f030a02040da832705de00a422181d509ae00ce5bb861d0412057a017c129001211fc240809b00a100a65b8800901ea18740018129038a091406984eb09de111c1c5808900da04c2012cb710c522dd40018009030a0c9c012804501fe037408d402580122dc401281b5064e0754221862916ea000c0c2812901020bbc01486810dba11fc01b8b71030a04a43148b750006002422181b5064e075401486810dba11fc04082ef005e15ac04180c103d100be0048b71030a04a43148b750006110c0da832703aa11cc01486810dba11fc019804f01020bbc19886c5005e2b7c2fd83870966062c4de80ba806f04c40c7818107060982019cb71030a002404082ef036a0c9c0ea80b509220e1c060402980122dc407b81b5064e0344014848109ae15a2014cb71030a002404082ef004211e44ae802914a60132014cb71036a00241938185016a124404180c0804b02f407f80dd023500860048adf0a3202cc177401d803a04845bb831f16e5007601b8b7b022204845bb8b75000608f40718057075e0c8c1cb847f01fe1a0407d802515be01045b881850c02294c0878029003a00842d680cf01be2614019811f16e6187415b80d68053010c0208b71022204845bb850516ea08f4004800301c60b3c18d83970d022dec06880390052045a019c0e716ea05441f080eb09e2042c5c48261124e051c48280d907d900a60198009063604440208b71004a2b7c5bd812116ee0e3c282803701322b0c27883b3019a00a4277404380122dd411e800301c60e5c0208a53004a2dc4300818515be2dec065832308fe049c2d780df12fa010c20080c90f9a2842021c23d00060cd4048403396ea08f400180e300ae0e5c3408041021e294c0128b710c02061456f80fb064603fc23f83af006e2dec0218033024e16bc06f898505d210041f084f1021609841868147124e030c1f6403396ea000c07182cf00822dc40c2802515be0444090823d00120c6c1cb8681064603fc01b8b7b006602640a8811701420a0c16880b680672dc40c28b77071e141456184f101a200e408b8049005a00cc1dd81c103d5010e2d6808680732dd411e80f7030a000c050804700720a0c12182f505f6015401e82d1008611ec04b404196ea0432012cb750006038c16780250222002411e8b71072e1a045bd832308fe0c6c07f80dd02422ddc02e895d054a04540be895316e62dd449682b7014613ac0898041013604b402c807b051901765b9812116ee04440048b75047a000c07183970d022dec02b832308fe1aac0128b7110b60e3c282892d056e0714482805d065a0214170405d90b62dd411e80e3075e00dc529810f0c6e137454080eb0d3500965ba823d0006038c1cb832308fe002408e895d14a6009442d8ab516e601340bb402596ea08f400180e3072e1a045bd82cf00ae0c8c23f811d030a))) (q (q (ReplayFast.packedGroup 4 0x215c05985be801f2dd4001804700020164021802516f500360158df1002234bc2d980ed000a0dd46dc83f280030004023860880032dec000800d004500065b98b750002015c5bb83bb088e0e2400a8505008e0904040800f08fe124c5bd895d0042294c054400f80123b3400a8eb716ea012c718802b1be2004469785b301da381412484430d8a1aec5bb801b079208dc36a800b02ba11040098047063602047c4804900ca3c7400280030dba1314273868116e23694012807f030e07f40c2801f1f321af478380450032148c1b58029007e0ab46dc81a30dee003c36c842300f100565bb800d16f600bc5b9400d96f600241248b75009201340258013008e2dcc221808100420034056833d002a2dd400680ad009a020a00acb7700d2135c260851c801b00245ba810316e6004c0238081004200342258093018e005402480630d02005c013800900262dd407b80110092198456e84c50aea017403a899d134209ba013c02116ee14141c782e115ba13144a5832e80472dcc0e2803a802700240098b770149004e00981cd16e5004e00e80090d9a0efc07b80270046004c244827d02c614cc24980710bca156c5bd808700662dca013c61716e5008e0118b7b056e2dca011c0090149005e004802b0636091401140118012009c1248b7b002e) (ReplayFast.packedGroup 3 0x25c07b8e05002234bc2d9800b0a0a0074718815d001e2b7400a8ecd002e294c020800d08fe02b45bd82370ada0e3c0e2861d056e028c0d786d50c6618dc29280190022004c0238b750006000402080ad0ada18cc540805900862dec1c7847f03da170478e8ecd0a0a3adc7c4804f012e34bc2d9802b1be2001470286bb0d8a135c00383b3005a1ba400d8709007200dc0d1808b0e163c9438985230d7a12e46dc83f2803316c41bf84eb09de124c1758089005a257408b835509da049404889cf05d21dd423180d4802f0074007801310ae02cc2df401580260074007801516ea000c0238001015e02ac04840158106)) (q (ReplayFast.packedGroup 2 0x280c333858d0016003c0548090800b2dcc0048b750006011c000800508e60104005809916ed0016002800716ed002e0048b750006011c000804100b2010c5bd868108fe17840e2832d0a0a03cc1c780850c120b82003c001008e2dd4001808700821e9c3d58054800b002475b8b750006011c0008059009e) (ReplayFast.packedGroup 1 0x8e000c000831f16e5000e5bb86088003000402380348003007403d8b7716e62dd40018047000201640028f07140e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008400820240000004000a000000000000020008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008400820240000004000a000000000000020008000000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008400820240000004000a000000000000020008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 101, 157, 159, 174, 202, 205, 213, 219, 230, 235, 250] 0x40008400820240000004000a000000000000020008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 101 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j11.mp hpred)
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

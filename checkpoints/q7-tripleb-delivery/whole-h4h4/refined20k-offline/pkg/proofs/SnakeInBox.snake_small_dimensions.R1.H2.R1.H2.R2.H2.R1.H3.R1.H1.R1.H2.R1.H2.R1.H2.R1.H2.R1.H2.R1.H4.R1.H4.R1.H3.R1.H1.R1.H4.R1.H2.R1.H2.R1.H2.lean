import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xc214427849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239464869)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a631461883)) (.fork (leaf 0xee1a433863) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xba1540e815)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xb215c2a849) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16224446889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021c434831) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d22a452889) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1762dc59833)) (.fork (leaf 0xb215422815) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23bc758af)) (.fork (leaf 0x15224444809) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61ec35863) (leaf 0x105e04262))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1c22844f89d) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2ec5689d)) (.fork (leaf 0xfa1742d81d) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x85)) (.fork (leaf 0x13e2744d88b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf21d42a835) (leaf 0x1388c0))) (.fork (.fork (leaf 0xda17426845) (leaf 0xb355f2bc)) (leaf 0x17a2b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e22c457831)) (.fork (leaf 0xe616c2a853) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x19e3346588b)) (.fork (leaf 0xe21a433829) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x15a29416825)) (.fork (leaf 0x1be2844f897) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b617c2d853) (leaf 0x128820))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023e47a8b9)) (.fork (leaf 0x117195) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61cc31853) (leaf 0x13683c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62bc558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x17e2dc59837)) (.fork (leaf 0xbe1642b817) (leaf 0x12581a))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19a2744888d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b635c69853)) (.fork (leaf 0xe21bc3584f) (leaf 0x1338b6))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x20238440861)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x125643274))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xbc5712e0)) (leaf 0x17e2c45782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e22c4578ad)) (.fork (leaf 0xc214426811) (leaf 0xc758730c))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1021f43d86d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1181c5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ba2744681d) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822e45a839)) (.fork (leaf 0xc21642a849) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a626c49883) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1e61dc39863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3945a8a5)) (leaf 0x15e2b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ea2f45a835)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b43584d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x9611421803) (leaf 0xbe16c2784b)) (.fork (leaf 0x1822844f821) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xc217c2b84f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x72064)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1dc39857) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11b806)) (leaf 0x2f0580ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 90 [94, 122, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1762d459893)) (.fork (leaf 0xe615c29813) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x20220430841) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d636c678cb)) (.fork (leaf 0xf61b435863) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13783e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62ec5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e27c4788b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee37c6b857)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10e615266))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2b452825) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xd619c31823) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x19222424809)) (.fork (leaf 0x17a2744d81d) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc05792f0)) (leaf 0x1de2bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xe214427811) (leaf 0x11f88e))) (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3ac6586b)) (.fork (leaf 0xf61cc3583b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ca334628c3)) (.fork (leaf 0xde19c31847) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbe15c0f817)) (.fork (leaf 0x17a2744a81d) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1722dc4c839)) (.fork (leaf 0xc21642b819) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16625449883) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c6585b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e62ec59893)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1de3ac5786f)) (.fork (leaf 0x11e23445883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4c821) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x5602c)) (.fork (leaf 0x1762744d893) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf21dc39837) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb5563234)) (leaf 0x3b05e0ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x16e2d4598a3)) (.fork (leaf 0xb615c29843) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2022043f841) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1b63346588b)) (.fork (leaf 0x1d21e434867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x620bc1682b)) (.fork (leaf 0x1be27c4781f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b61ec2d853) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23746689d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1da3ac668cb)) (leaf 0x1d62bc5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee2dc53897)) (.fork (leaf 0x1ae17c2b853) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2444788b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e636c69893)) (.fork (leaf 0xde1ac3384f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c440871)) (.fork (leaf 0x1ca29451825) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021842c821) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x18620c21803)) (.fork (leaf 0x17a2744d895) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1021e43a859) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11d80a)) (leaf 0x15e2ac5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 41 [43, 45, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 114, 18] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1622bc54831)) (.fork (leaf 0xe615c2a853) (leaf 0x120890))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d232462889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf616c1d81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1b617c2e85b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16a2744a893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61cc31833) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x17e2ec578ab)) (leaf 0x1d62ec568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1722dc598a7)) (.fork (leaf 0xb215c29847) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19a2744688b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b42682d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227448821) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x10f1bd)) (.fork (leaf 0xfe17c2d84f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x610a212422843084)) (.fork (leaf 0x17627c4d88b) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1d639471863)) (.fork (leaf 0xfe1dc33857) (leaf 0x12363f272))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb956b236)) (leaf 0x1de2c4578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e62d459893)) (.fork (leaf 0xea15429845) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14624c41803) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61b43584b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xea1cc1a833)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfa1742d855) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023e470881)) (.fork (leaf 0x1422644a889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d439855) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb155b2b4)) (leaf 0x17a2c45682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12689c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x12223c46889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1de1bc3384f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2bc538a3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x2023045e8b1)) (.fork (leaf 0x1c61cc33863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xda1341680d)) (.fork (leaf 0x1422744a81d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4728c9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x11e88c)) (leaf 0x1de2fc5782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1a214427849) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1de3b4758cb)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde1a433827) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1822e45b839)) (.fork (leaf 0xb215c2a819) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c698cb)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d22e454889) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e62dc59893)) (.fork (leaf 0xea1742a845) (leaf 0x123896))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fe3bc758af)) (.fork (leaf 0x15226444809) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d61ac3182b) (leaf 0x106605262))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xba15426845)) (.fork (leaf 0x1822844f899) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1742a84d) (leaf 0x12a824))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x87)) (.fork (leaf 0x1b627c4e89b) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc39867) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xb4561234)) (leaf 0x1da2b44682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1622b448831)) (.fork (leaf 0xe615429843) (leaf 0x121812))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23b4758e5)) (.fork (leaf 0x2022043f879) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1d6334658c3)) (.fork (leaf 0xf21a433849) (leaf 0x130830))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xde19c17827)) (.fork (leaf 0x13e26c4b88f) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x110a1f)) (.fork (leaf 0x1ae2644b893) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61cc29833) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec578ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x16e2cc4b837)) (.fork (leaf 0xee17c2b853) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1e638c69873)) (.fork (leaf 0x15a2744680d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e635c69893)) (.fork (leaf 0xe21bc3382f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1021842f821) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x12620c09803)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xbd5732e4)) (leaf 0x1622bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822c4578a9)) (.fork (leaf 0xb615c2a853) (leaf 0xc8589310))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1d632c5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ae324638c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1722d454839)) (.fork (leaf 0xf21642a849) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x13a2644a893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61dc39833) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x17a2ec568ab)) (leaf 0x1d62b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea2d44a835)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x124898))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2444688b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xda1ac2682d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822844e899) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2d857) (leaf 0x12b826))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x79072)) (.fork (leaf 0x17627c4d893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb8569236)) (leaf 0x1622bc558a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1762d459833)) (.fork (leaf 0xe616c29813) (leaf 0x122894))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14622c41803) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xf61b43584b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x720dc1a833)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21742d81d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13225c4a889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c237c6b89f)) (.fork (leaf 0xf21d439855) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc728e3)) (leaf 0x17a2c4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1bc3384f) (leaf 0x134838))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619c31843) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2844e895) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1ec3585b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc157b2f4)) (leaf 0x1de2bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1822c4578ad)) (.fork (leaf 0xc214426849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1de3ac718cb)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xce18c23827) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xee15c1b817)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822e45a8a9)) (.fork (leaf 0xf21642b819) (leaf 0x12781e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a625c49883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e61d439853) (leaf 0x1358ba))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1be36c4f89b)) (leaf 0x15e2b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea2d459835)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023c4778e9)) (.fork (leaf 0x19623c45883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1da3344684d)) (.fork (leaf 0xe21b43584d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xa213c2684b)) (.fork (leaf 0x1c22844f891) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17a2d45689d)) (.fork (leaf 0xfa1742681d) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x5d03a)) (.fork (leaf 0x1762744d88b) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x2023846f8d9)) (.fork (leaf 0xf21dc2b837) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb6565234)) (leaf 0x3b0580ad1542904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xb615c29813) (leaf 0xce595242))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1da3ac728ad)) (.fork (leaf 0x2022043c841) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21a433829) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de3ac678cb)) (leaf 0x1d62ec558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xee15c29817) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e27c4888f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1de1bc35867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe61ac33863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1322240c809)) (.fork (leaf 0x13a26c4681d) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e42c839) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbf57723a)) (leaf 0x15e2ac4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822c457831)) (.fork (leaf 0x1a615c2a853) (leaf 0xca58d240))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1021fc3b85f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x14227c1081f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61ec39853) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1722dc5a8b3)) (leaf 0x1d62b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1722dc59837)) (.fork (leaf 0xb215c29817) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x19a2344580d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1da1b42682d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xee1cc2b853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xba56d236)) (leaf 0x17e2c45788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 91 [92, 89, 27] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1762dc59893)) (.fork (leaf 0xea1742c855) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3945686d)) (.fork (leaf 0x18628c41803) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x19a32c6284d)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xf61cc1d833)) (.fork (leaf 0x14227c4e891) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xfa1742d84d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x20238460881)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be36c6789f)) (.fork (leaf 0xea1cc2a835) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xb255d2b8)) (leaf 0x1da2f4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16224447889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1bc2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722a453889) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe61ac31823) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xde13c1780f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1f23a4728c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc357f23c)) (leaf 0x3b85f0af1542984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xe214427849) (leaf 0xc4581300))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1d239454869)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a632c61883)) (.fork (leaf 0xd219c31827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2844e81d) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1722dc5a839)) (.fork (leaf 0xf21642b855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16228448889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d22c454889) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e62dc598a3)) (.fork (leaf 0xea1642a815) (leaf 0x123816))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19224444809) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x20230440841)) (.fork (leaf 0x14227c4e821) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc21742a81d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x7)) (.fork (leaf 0x17627c4e89b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xfa1d42a835) (leaf 0x11de34270))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x11a804)) (leaf 0x1da2f45682d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1622b454831)) (.fork (leaf 0xb615429813) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2022043f87d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d21c434867) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2844f88f) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2644b893) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61cc31833) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x17e2ec5b8b3)) (leaf 0x1762bc5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x16e2cc53897)) (.fork (leaf 0xb215c23817) (leaf 0x12589a))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1e638c698b3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e635c698c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xde1ac33863)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1822fc5789f)) (.fork (leaf 0x10aa13) (leaf 0x12c828))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x11620c05803)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ee1dc33837) (leaf 0x125643484))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xbcd722e2)) (leaf 0x1de2c45788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1622bc56831)) (.fork (leaf 0xe214426811) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021f43a86d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e324638c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc21642a819) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61dc39853) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1622bc568ab)) (leaf 0x1762b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x16a2944a835)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x124818))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15a2444688b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de33c4784f)) (.fork (leaf 0xfa1b43582d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xa611421803) (leaf 0xde1ac2784b)) (.fork (leaf 0x1c22844f821) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xbe16c2b84f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x73066)) (.fork (leaf 0x1b62744d81b) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e63ac728e3)) (.fork (leaf 0xee1cc33857) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb7d68236)) (leaf 0x3b05e0b015a2a85208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 90 [82, 74, 26] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xe616c29843) (leaf 0x122814))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x12622c41803) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61b435863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x2023fc778bf)) (.fork (leaf 0x16e27c4b817) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1378be))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1da3ac728e3)) (leaf 0x17a2b45582d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee35c63897)) (.fork (leaf 0xde1ac2782f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1c61ac33863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422744a88d) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc0d7a2f2)) (leaf 0x15e29c4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1622bc568a9)) (.fork (leaf 0x1a214427811) (leaf 0xc658523e))) (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1da3ac5586b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ca334648c5)) (.fork (leaf 0xde19c31827) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f22e45b839)) (.fork (leaf 0x1b21642b849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16625c49883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b634c6589b)) (.fork (leaf 0x1e61d439863) (leaf 0x13583a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762bc568ab) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2d459835)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13623445883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1328b4))) (.fork (.fork (leaf 0x10210418821) (leaf 0xee19c2b847)) (.fork (leaf 0x1822844f891) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1822f45689d)) (.fork (leaf 0xfa1742a81d) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x5b036)) (.fork (leaf 0x1b62744d893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x2023846f8dd)) (.fork (leaf 0xf21dc33857) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb5d64234)) (leaf 0x3b05e0b015a2a84602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 40 [39, 8, 104] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x16e2d459893)) (.fork (leaf 0xe616c2b853) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2022043e841) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d63346588b)) (.fork (leaf 0x1d21a433849) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b616c2981b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16e27c4b893) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3746689d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1be36c678cb)) (leaf 0x1d62bc5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x16e29c4b837)) (.fork (leaf 0xae14c23817) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15e27c4888f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e636c69853)) (.fork (leaf 0xde1ac3382f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xae12423843) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x12222408809)) (.fork (leaf 0x1ba2744d895) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1021e434839) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11d88a)) (leaf 0x1de2bc5588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1822c457891)) (.fork (leaf 0xae15429813) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1021fc3d83f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1422741081d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x17a2ec5583b)) (.fork (leaf 0xf61742d81b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2744c895) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61ec39863) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de3ac578ab)) (leaf 0x1762b45582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1722dc59897)) (.fork (leaf 0xee1642b853) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc59873)) (.fork (leaf 0x19a2b44688b) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b635c698c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xbe16c2b853)) (.fork (leaf 0x16629c51883) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1822fc5d8af)) (.fork (leaf 0xbe16c2781f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2402803004003004)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x13a844))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xb9d6c236)) (leaf 0x1622bc5382f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1762dc598a3)) (.fork (leaf 0xaa14c22815) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1da394668ad)) (.fork (leaf 0x18624c41803) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d636c6584b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x131832))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14227c4e899) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba16c2a81d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c470881)) (.fork (leaf 0x1722844c889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1d439835) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xb1d5c2b6)) (leaf 0x1da2c45682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1822e45b8b5)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14224447889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1b235c64859)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110619268))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1de33c5788f)) (.fork (leaf 0x16e2bc53827) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x2023045e8a1)) (.fork (leaf 0xe61ac31843) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2844e88d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc2d7e23c)) (leaf 0x1de2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xc214427811) (leaf 0x11f80e))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1de3b47586b)) (.fork (leaf 0xf61cc3585b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ca324628c3)) (.fork (leaf 0xee1bc33863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ba2f44e895) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1722dc54839)) (.fork (leaf 0x1b21642b855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23dc798d7)) (.fork (leaf 0x12e25449883) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61d439863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1e62ec598a3)) (.fork (leaf 0xea15422815) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1de3ac678af)) (.fork (leaf 0x19226444809) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x19a3144684d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xbe15c27847)) (.fork (leaf 0x1c22844f899) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xba1542681d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x4e01c)) (.fork (leaf 0x13e2744d81b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21dc39857) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xb4d62234)) (leaf 0x3b05e0b015a2904602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 42 [34, 58, 10] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xe615429813) (leaf 0x121892))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e23b4758cd)) (.fork (leaf 0x2022043f861) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1d636c668cb)) (.fork (leaf 0xf21a433829) (leaf 0x1308b0))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xee19c1b827)) (.fork (leaf 0x1be27c4b81f) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b617c2d81b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023f47a8bd)) (.fork (leaf 0x16e27c4c897) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ba36c668cb)) (leaf 0x1762bc5582b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xbe15c29817) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e638c59873)) (.fork (leaf 0x13e2444788b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842c851) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x14620c11803)) (.fork (leaf 0x1422744d895) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021e43b839) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xbdd742e6)) (leaf 0x1de2c45782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e22c4578a9)) (.fork (leaf 0xae15429843) (leaf 0x120810))) (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1021fc3d877) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ae33c638c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1722d44c839)) (.fork (leaf 0xf21642a819) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1101f7)) (.fork (leaf 0x16a2644a893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61cc31853) (leaf 0x114621440))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1da3ac568ab)) (leaf 0x1762b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xbe1642b853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x15a2744688b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233c66851)) (.fork (leaf 0x1da1b43584d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb215c2a853)) (.fork (leaf 0x1422744c821) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3783f0600bd1742d04e03c)) (.fork (leaf 0xbe16c2b81f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x1b627c4d893) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1d6394718a3)) (.fork (leaf 0xee1cc2b837) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xb8d6a236)) (leaf 0x1622bc5388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 2 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e62d4598a3)) (.fork (leaf 0xea1742a853) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x18622c41803) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d61ec3686b) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7a0ec1a833)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1822f45d89d)) (.fork (leaf 0xba16c2a84d) (leaf 0x129822))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x2023f470881)) (.fork (leaf 0x1422644b889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf21d439835) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb0d5a2b2)) (leaf 0x1622b45288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12681c))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e27c4780f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee35c4b857)) (.fork (leaf 0xde19c2782f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x118a2f)) (.fork (leaf 0xe619c31823) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ba2844e895) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11e80c)) (leaf 0x17e2bc4782f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1622bc56891)) (.fork (leaf 0xe214426849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1de3ac658ab)) (.fork (leaf 0x104a07) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x10f1c5)) (.fork (leaf 0xee1bc33827) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x4207c0e81b)) (.fork (leaf 0x17a2744681d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1822e45a899)) (.fork (leaf 0x1b21642b819) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16626c49883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da394568a5)) (leaf 0x1d62bc568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2e45a895)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19626c45883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be33c6584f)) (.fork (leaf 0xe21b43582d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xda1ac2684b)) (.fork (leaf 0x14227c48821) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2d84f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x6a054)) (.fork (leaf 0x1b62744d88b) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023846e8a1)) (.fork (leaf 0xfe1dc39867) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xb6d66234)) (leaf 0x3b05e0b015a2a85202c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 90 [92, 94, 74] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1762d4598a3)) (.fork (leaf 0xe615c29843) (leaf 0xced96242))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x20220438841) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b616c2581b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1181dd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1be36c6b8d3)) (leaf 0x1d62ec5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1ae17c2b817) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15e27c4788b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd619c31843) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x15222414809)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfa1ec3986b) (leaf 0x128649276))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xbfd782ee)) (leaf 0x1de2fc578a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1622bc48831)) (.fork (leaf 0xb615429843) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1021fc3b83f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21a433849) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4d897) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b61742d81b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e61ec39833) (leaf 0x115623444))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17a2ec5a8b3)) (leaf 0x1762bc558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1722dc53897)) (.fork (leaf 0xee17c2c857) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15a2744888d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b635c69893)) (.fork (leaf 0xe21bc35867) (leaf 0x133836))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf61cc2d853)) (.fork (leaf 0x16a2a4528a3) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xbe15c2781f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17627c4d81b) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e63ac718c3)) (.fork (leaf 0xee19c2b837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xbbd702de)) (leaf 0x1de2fc588af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 41 [42, 45, 33] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xea1642a845) (leaf 0xd259d338))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13224444809) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1da3346584d)) (.fork (leaf 0xf61ac3184b) (leaf 0x105603262))) (.fork (.fork (leaf 0x10413f) (leaf 0x1722d41c835)) (.fork (leaf 0x1822844f89d) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xba16c2681d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x5)) (.fork (leaf 0x13e2744d893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ea1d439835) (leaf 0x138840))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xb2d5e2ba)) (leaf 0x17a2b45282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1722dc5a899)) (.fork (leaf 0xc21642b855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14224446889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba36c698cb)) (.fork (leaf 0x108a0f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d22a453889) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19631461883)) (.fork (leaf 0xde1a433863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1422744681d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1f23a472869)) (.fork (leaf 0xfe1ec3983b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc357f2fc)) (leaf 0x3b85f0b015e2984702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd5c1aa416582ca3d7a1afc1651eb90d6e2d88b390b4d0d661ab873286a31bac37b835106af2ddc39a43558dd21bd439943538f32287a1a8c6eb0dee1cca1a7c6bf0d250cfe305833e869716f412085ac869316f42d643478da226621a2c80d10222b820b2cf5902ca3d6a19fc9a50d8a270419f43438fc61f7c19e43398cea0ce21a0c849108e04ba19fc927132d0c664b28318867b1cb45c2872e867323a4361872c866f2114421812e86531e3c56688c111d21b0c45443258f32287a18fc78f14450c664b1812e86271b144de8996861f1f245c987c6860f2a1c5468ae085df0bbc56642fd92d22114365869285f323a445442f392ce04ba172c3f116920fb2170c92714350b7e3b88ad085bb2b3419982f885a70be456642cf91821e643318a330f910ad61cc839302590ace0a788370ec61d7214cc18b0a210a560a787630f2a1d72149c23b05f10a4617c8b3d05e50a2e242848102650a2638c8ac6850f17542d3427b886610d409642798e3a2b1a13bcacb0baa029c14b42758286051409942739596175c055829684df2cfc42b426d8bae169a135c5a704d310c4217812c84cf2b2c1508b2705390996211841f0259098656384c70116044204bcac7098e025c0884259884e1094096425787ee0ff409942399ef63e2a0e5c1cb1bb108ce0e58dd6845b072c6ea420d8396374a105c1cb1ba105e60bc8cee841305e4676420582f233aa101c17919d108060bc8ce6832b065467041ff832a337a0fec19519b907e60ca8cda83ef065466c4197832e330a0fac197198107ce0cb8cbe83e3065c65e41ef832e32ea0f5c00b196507860d08c5c83bf068462d41dd834231620edc1a118ad07560c98c3a8333066461541d3833230a20cdc19b183906b60cd8c1a831f30340d6818f17fd07460d68bfa80b32b0c02c41cf885a04b20e6c74b0e9a2b820e5cdcd0002373a0e2c08b010106f64ef89e1025d06e63e78b710f9906766198c350133026456740af8d6602bc5654197996e053c65c419599aa335c0c6c77b159606345694191998a2c84663417b99e233cc3c8417999c6057c67241699946328463b8b1b18f1047608e8c8c8017002c64e8c8d02d6002c0cf81a1193a05a46268c5d18de002c0d08193193a05a464f8c85190e31dc63c8c6b18b606e4625416b98c22c5c6314169991a310c5858c44801706f40bc81a118be067c628819d18820664618819702d605ec0c8819502d2002c7c48f871781002e0058bce82d305a45ee4195832a2f9a0c8c19117e905ee0bd8c0482d705ac60a4197832e308a0bcc1a1033e064c0cc819b18e631d46318c5d189a313c6228c3d185630740e2818f02f22ff45ff8bf917da03ec5f541c5981a1c9460441bd8342067c0c98c89191631dc63c81b718de317462781b9987630cc5818c34836f31e463b8c611626318a0d6c1ad17d204fc5f541ad82f22fb20d0cc5302a231520cfc193033a30fa0c9c19f0342064c0c78179181e30446048bfd17fe2fe45f680f917d506860cd8c1e833f0664616419d833a066c0cb8c20833b0664617419b982e000c60c4199984a051c613419782d6064c609416b82f605ac601417b832205ec5f94191832a06445f24195832a065c7c38f85177d065e0058bcc832b05a45ed419382d6063c600416b82f605ac5f8417b832205ec5f141918322064c7c28f831779064e0058bca832305a45ec418f82d605e45f7416b82f605ac5f0417b82f6063c7c18f811775063e0058bc882f705a45eb417982d62f7c0bc817b1efe3df45db417b80162f120bcc16917a505ae0b581791f023dfc5dc417980162f1a0b5cbd502d32b0c5e8400b957e2f0a004c00916de002a0b3c00916da002a0b2c00916d6002a0b1c00916d2002a0b0c00916c2002a003c0091686002a002c00515e2001a0afc00515de001a0a8c00515da001a001c00515d6001a000c00115d2000a0a7c00115ce000a0a3c00115ca000a09fc00115c6000a09bcac515822b72099cac3157e2b6a097cac1158a2b62096cabf15862b5a095caa1001504a654f800a824f273c00541259232001a091c77d000d047e35d8006822f1adc003410d8d22000a085c68d000504263458002820b1a2400141038d0e000a080c681000d03f633d800681f7192c00140f98c92000a07bc0070c86001207ac0070c820012071c0030c7a0002064c0030c760002063c0030c720002062c0030c6e0002061c0030c6a0002060c0030c66000205fc619001102f63088008817717b400440b98bd6002205bc4e9001102d61c7800481670e1c00240b1870a0012051c359000102761a48008813706840024087833e0012042c19b000901fe0cc800480fb0654002407b8326001203cc165000101de0b1800080eb0584000407182be0002037c0c9000901b6062800480d7030c002406981820012033c0bf0009019605e800480c702ec00240618172001202fc0b70009017603f8000809301f4000404780f2000201ac06f000900c60358004805f019c002402d80ca0012015c061000900a60188000804f00bc0004025805a0002011c02b000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x8b40ed84c11b71076e2468dc683a708340e984c11b6d074e2468dc483a3074410280d5199a07f20e8c17b19f106b60d6820303f207c466541ad82f633da0cec1db08b606740e981ad03a2125a2a9c665008a2b1a2a8c9dd0ece20dc29743e1959e3ad42648eb6878b0f14565426b8ba609aa053c147014e0f822a7c147011202022a6cacd11d212b2252cad30ba612922a4c579143d151e0a380cd014e02021f3ca2d0ee21f3a1f2c2a702ee0f9c1f24445827e111228dcad314920de428d438d829e0e321e3c14707c105fe565817f078d00260048ab48a3f051c1a742fd828e0bf2201cacd060a0a4a0b1c56302c6147c201858288b303840a380a90836091c22c454588f62c2423a4543932a2e344cd42f5959a0bc459682f48a7f16c459e85aa82a322a456640cb82a2032a288c51115a514f64398aca800f001c47e444b88962b3a29dc001120914de4f88ad082cf059c30a4115822a2b1a29ac8ab159913ae4538acc86bb00041ae416d829e05b2226c44d159d113e2278ace88a7114c567416182c213aa228c451159d14ce0a38080821f043c563411982322b1a088c111158d044e0898ac68a6304fc0194391800a0e42289c51315a5146628d8ad28a2f146456941a38a2e2b4a0afc15f034501ce00180728a5f053c3ae429b85362b2a14ec29d15950d36003834c853f0a7c565452593e62b4228ec9f515a114564fb8ad08a1f059c556450b80122ad2284c8ad1599141e17a8acc85ef0bdc566429185222b32282c1470d2514064578acc89cb22a456641f3914a2b320eec0090c41066e28f852515bd03560f980d5195632b46518ca102d2066c06a8cab19421d0c651419b958e052c6468c9118fa066c0b5cc610dc2318a06ac4e503ba32340b581dd191a140427280d5033631fc63281db08b606740e981ad092e07445fb8af717f114060ee8c8d09ca2b1c63c8c7d01aa066a0b5cc7718fa05ac0cd40d598c2035463143ad959a229c5cc88aa874f0e9c1d6812c89fb2b4c2ef8ad30316065227dc993174e2662279cd251026349a0a4cac701a6052408944e9943e2ea450b4497892e302a0eec1dd1929119e2338f4e89cf119c7a644e583ba325a0cec19d186d116e22d8c4689c73ca4795857915a5135e2ba856315bd0ffe71e83ff1c7d13566ba88831aed08de40f8237026e001409944c19b6609746d844b99b0636146ba8d771ad22d046b044b590de2b2a257c8e9114912b636e88a4894b0de428d44a381d2182c17d44a183122394565449d872a136c219449b948e0f7c50b44998bbe0a5a205cacb054a0a7a0d5c5730356152a198c7950f3a04ba12ec8ed159a0cc44798aca83d72b3418482f083bf097c12e812c83ab1ac439641b7836a0bc20d0c6750cee0fba0cfc7ad0f5e04ba0cbc51515a506562bb842e832704fc32841918f521e8409741799456276421b411d890611fc56f40f39c7a102c71f400b832212640bc81950332334c0cb81df03aa002c0c9819f034232cc6508cb518c206dc08e8c6318c2328c6508c33186a03cc3738ac6823b30ec627811d18c6328c38f8c44823b31746258c5b18e2321408e8c9883ab075463581eb02d232020efc1eb02d2077c6428c9b001632d224cc17b19f906466888d0f093233fc0c844998332333c0ff820903eb05ec67d419983ea12640ee8c9b0332077c64344999962077464a8c8d195e328c58e8ca083bb06646418c81036e066e0c78c668333063c0ea8c6c831f077424c849b0332066c24b818e8937067461c449988b6312224bcc090cee301a246cdbf000e3702244cdf9000a37ea243ce0712763822236cec109c23b0a234cad11e3e28f479044679e9616fc7a444659ed6059c7b641e19ee600247ba41df83aa31c40f0845b033e31320eac1df08ca06740ea446588b6312a230cded15a60dec6f5445f81262b3a14bc29715951176179812f125a264a162cd75058a35da22dcc43015e311222cc08d0101115e50f8bad1431112634d8856888b1b0432b865088873c0c2918f04887b2b2c2ef842915960f14052813288532b2c0c183c6839f10a40e742a185422b2a21cc06f00d609fa21bca191736288221ac6dd11d21cb2219c25702660134172442f86f21442216c9d513ae04ba211c4df00a60fa208bc731022e107e39e813687eb08f411f812c87cf2c1414143e5854e05dc14243e384ea04cc01f811a87c308fc04043df925e24d409743dd81ae036c09643db89fa13ec09643d989c20fca08bc731022e1cb21ebc25707990f564f78ad0878f0a9c14f43c5852e0a7403d83c3855204ca1e0ca2d15a10efe46088c3158e131c1dec09502210eee50b89d915a10ee6515892514310ede5668333034e0a42179c96905e50ed65668793108e229a1abc60906ae230456643b3924604ba1d8c967124626521d1cacd11820e8a1d7c6c513390eae365896913290ea656688e7107e22aa1b4c8e906d10e8e566878b0d8623a4454439f92122b421cdcd2b1a810ab66ba82ad1aed0bc61788acc871f15dc1f7438d8eca1d721c5c7e30fd61f2a1c4cf3302c63cd21b0c9a506c10e1e74684871d1d0e1620c85aa8707398473a43819d9a0584767437f948e288a1afcf5506bd0df65ac85ae86d721dc565436991821b0c3cc834111610d8648e831286af182456686c30f160be21aac6e90dea)) (q (ReplayFast.packedGroup 6 0x2a111c22319fd154e76c84f91db508e666282df198d06760ce855304711ace7b481e08d4b066406a46a18dae1aac282469f80c2017c08a405381a206cc029469d8ad2152a34ac6db0cde18aa349cad306f215a4288410d836600da085c10d02161cb20cac19515a51a465018a01026d132e26184cb15bd1a3e0e081c314310ede56680d1076d0e3e1bc838e8d1b04bc0c886888d1713844dd847a8d131b6c33781928d0f0dc424085448297328c0a58ca08d0b0de4269847a8d071b5c36d812e80a7014c01b468193a629d201bc0370a6103ee3b187c881f303ec07c872c81fb1ccc07e872c8cff1cfc3a08ae08cdb04dc33681168cfb1cec35387328a3f1aac28f467b94761dbc187409f86ea0d72041c09f010519e63a3874515c1101620281328cd317542d941ad901604da0c7cd75110e35da0b4c18f02d206b2333ce470a7b387471845179e06280c782402f822a00bc08842239a4a088c693448f9d1a123c74744b595a6065c5a48516861b3ba477c42539a96354a128cd75111235da091c53d024612d2123c25104a604b2122c245048e04b2180c30d06022b7a32ec87b0cb919966518ca102a6056409946618a5e04ba32ec88115c1196e7428e9a8107020c29946599bb60d9c6ee41018f9204043e746559dda3bec78543b7876e2b32329ca450a150ede18483b68ca30cd456f464f8f121e34097464d9aa635a2325c6990a09192656682ef1656141a323c73717021cc2322c73b0d521cca321c2490c8316f42d4463f8d5a141231ecacd06020c8c148435b959a0c04190850681bb23041ad40d981b20374096436786ce2b3a31dc0d901ba185a31cc255045118de45c835b8f1622c20aec5d706b5056e0ae815b15bd18d62eb834a8a6b07cc5ca85348c6719640c946318f461e7c097462f86560bea316c7970f2604ba315c65b03250fd609683f50c4d13e627c8ad28c5305cc0c3816c8c4f05cc0d2816c8c4b1e945238a16824b147409283d48c4722e430ac799116108a606f8614844b0894114828a8c432b2c14f8b0d05410ef656383150779187e1b1835c8c3b16f41a585ad10822b2a30dc4eb1162095430cc8e71595185e27b84f50259086e10d821f026518561958309034e0bea309c9db13ba04ba308c939132513262648ace8c1f3a6c74e83871d02398c7364603959a1e2c45c85088c032b343d186e503e5046656381191602044a2fbcad30bbe062428845f5812204522f6cee71ded083676e8eb9041917ae7498ea48aff39a474145739cd239f22b7ce431cb1074e0e98e2c891b38647164487891a121a2b6cd7b1b21159e6bd8d968ac708dc6b2455f9a9e35922aecd4f1ad508061008d4082f705ec68e44c19a0a3472244c17b1a2d11866828d16841707e42608e4483f3074c2448e2e83a711840e981f90416378a230c4611c35074e2ae81d30ade36a22aec4970ada364a24bc4690ace35f2234c2370ac6359a11bc2370abe354211bc2010aba350a100c1f7040234b20fbc17b03ee34620e2c147002609640e2417b83de05ec6834033801e003409f8053056a00ca040c14701ae022c1298080845f2064117823688cb2b343d188e90db222921a7c9650d32051c41c86ad069d016e307805a831f063c2bf41ad831e32440d68469195107be0c781ef08ca324a233c49708cd0e261c485728bd3125c2b945e79dfe3c422f2cf011e1d178e77f8f0e8bbb3b8c77945d99dc63bc22e6ceb10465172e7458ea08b8b3a2475045b19d163a7a2d2ce891d3d168e7308e768b4338e472745999c76393a2cbce3b1ca116561028e24839736740e545939b3e072a2c6cd731b0d162e6b88d868b0b35cc6c445839a92356a005c00b1a7116060058d368aff32440f7418f8afe063c634457f98ca31fa0f0cf6303c108267b081e083ff3d8c7b341f59ec23d9a06ac0d51a41074606a8d1e801703540058d228333074468440d58afe07d410481ff01aa0664668457f83a234322bdc1d11a1507867b281e082cb3d5c0b244679e8e119a2b9cf4508cd139e7a184e68ae33d0427343899e3a0e2224bcf1b071111b678b849688b73c5422d42339d7e08ca116cebd04590e0675d838108da3b1a1c0c3811da51306715848988c2385a102cde90409080e6f3820283fb37940fe44879bc207e2230c20b090e12246ef84611bdd12262448dfc890f121c70541cb9b5e072a0f8cdad03e1076e6d581da891b369c0e9420b8ade082c2468da5098236d2246c48d1b8515be6c7856d9af2159e6b185639a9a157e69f855d9a52080668a81f782f6340a0f7cca7035905ee234817b040207dc6648ca503dd05ee0bd8cf488d3323c232cc6518f506765fc819c84732fdc0ce41e1847207842328f7083c307847bc4239847211a42328f6e88d307847bb438987123cc42348f2687130e2479d4497892e3cbc2348f24892f0e2479c445b88b63cb42348f2288b70e2479b4233846611b4765423387023b5a116c22d08da3b22116c3811da90836106846d1d8908361c08ed0840b081410684611bed08362448e04840b121c7094203840608142308df4840b12247014203890e38420fec1fd040611846f94203891238020fec4871c1d07e60fc81fd08c237c20fec4891bfd07e62438e0c8397072c0fc84c11b7907e62468dca83e308cc0f884c11b7507c62468dc883b7) (ReplayFast.packedGroup 6 0xc1412482fa82530f54094852484672b340e086b881f732340b58168806f00dc09f8531025e011407d41fd846617720edc1db03f907460e88d328cb3035469a45dd8d9a1772102c6cd1ddd080e1018659040a389a411c2031c4520861018e20845b3abc116478d81d620822bcc57915a50c7618e88d5158d1c7621688228c1b1b0c38e44758c1a0c1406f81c10c5d099e56585df014a099c0378474801329140044497959a23a424b46958f1a1a5238ac0f50e2918e656983790af21442314c60b0c7106960d28628878f106c41f83c701562b2a1e3c83f159602341e341c5801a07120e4c92b0391033e02880ce8f2f13d43cb477d8cde1df23bfcf031e0a110c3bf47878f0e2b32086c0db021914d629a8acc898308e426048638d5e0bf22fac5f5158d207640e8aca90c324e449b812e90bf0384299485d8da2215e472883f01b9214e2768ad290973ab411647fd8cea1ff241ac0550a6120962ad8166904704bc0c8877910521d9a410c0ed0259207e32b85cc8ecf1d9c29741c98cde0722319c66f0c65207619682668f6b1ed4568481b89b612ca404c0e101ca04b22ecc42d086d0f861f085d883532b3447289390f4a2022067c0cf035200da02fc05f00c60a0240cc939126e1fca40bc92d12661fca391ce9707031c8c7548380902b2b3400f801709ca13ac12e8ba3078a0284565480d91821faa404c7f303e520164fd8f0480d701ac037828080cf019c03682809007007c00b8acb065a0f120d6c80f03591ffe3cc88c10fe622c23fbc8e711611fce41e883b025d1fc649889bd13251fbe56688c30fd713945d184ea8fd324c43d745eb9c7a2d5471f420d8bd60832284cacd0f16239428447db88322b3a3eac419159d0ece49483b28b5f16a45ae85ae8fa326f439647c7959a07cc5c385088da71e9c09789371325052e0a586d318c605a464686e901a231dc0f7414b958e31e43708c6302951ef6365869910561e6a3ddc1af036604b23dbc191142d1ed63b78a2d07a91ec65658d5f09aa35a46bf46b3958e31e40a546558b2a36642d081f10706080c2d28e2107c238d42ec8e4b0bc6397c2f48e7102ca3a143598e9b06be3ab42b8822d08da1b3432a47af93362e244c9400991ea00221e1c2a707851eb621087ab8b7a16ca3d3c95b12be04ba3d1c93712b626523cdc95f0d5e14123cbc4250f2b0d8c1c9809e8973361425c8d5f1ad11e1e17b8b1105dd1e161f78b4707d91e0e09683dd0a611e063c6865703251dfe2948ade8efb1e34222477b863a0c1417cc2f915990f3e1e78b45079908d627083ec806300c401a810e846308c411a8ade8eef0334067812c8eeb13244cc47738d9a3bb22a2c3790a891dc61d8899512520d023b6c36502651da65a2844e8d231a445698189096915ae569856b0a211d862958ad28ebf1324227475b952229d229bc477168e11d20bac1750a6d1d6649684e28ddb2b3c2298b01089902c60588407026501e63ac86090b36167c3ad807100f21bb4569475d8d22000c099475b8b36163c34946ed82da2b3439084a10dd90f5e01f839707ad1d6630486dd1599061e0c38510832f2b4c0be816d010a065a3abcacb053e2c1c14d475582e60c5413e440988122b7a308c9930c221d1a3a6cacd106622e41d6474b92721d1e49b83408e8b0c7413e472f84ba23943978aca8e83230c460810f007e2b1a376c6ed0a691cfe3c582f88e7b0bcc53a46038c062b32397c0ad052d180e47286028e570444033811284db0954136472989be02b4238441f8e76107a393c9a5132d01fe13e807f05011c9633a873082e305c40be816c8c6f105c1bb861e816b02d409945cd8ede28b43e4457b91d218da0a5c16903de052c6464553959e1064280c5bd0895138e4de86dd13250be636e82f8892f1b0c280446789c6119a1f0c3e10b9908362a983e10419116e271845a87030f841c04239847215ea243c659090d07f632c81fc833b08e40ce84971b2d080e32c82028b2b19642ca41d1847207420ccc239033105ee0ce823902f5035611c80d483f308e432c819d03f1074e0ce82390cb2074a2b1c239033a158a234c239033a11a2105c19d047219641058e588913067411c8488840308e40ce820083ef08e40ce81f683df08e40ce81ee82d308e40ce8168846f08e40ce82371ad5160e00585828bd3138c2f4438989c60e22236c4e308d917762a985dc8bb3154c2ec422d87c208b2119c3e11d6608ca391c5531dbd1b362a98ee08d931b24366812e8e4306240b6471f959a0cb4201471d91761c2a38dc1bb037e04b2257c4af15991c660c5829e8d832b3417b8b1905a518ce36087a90325072636087a90c65071e0e381c902591c5e1568d828e2b03dc33581168e1f13844dd837908e11c2e47487a511610dee1bd8ad28e0302cc09946fb8fa22e3c3e546f9958e12fc37bc03902211bd66ba82c31aed1bbe1fe803f07a115262a48ad28ddb20fc56546eb959a0c1417a46e999461d0c65043a9959a20fc56683a911ce2e5445246e79e061a4478246bf959a0cb406885068d7b067411c81f709e60e6a1fcc3f907f62b7a35dc25706de0fca1decac70086131c1de46b986560b4a35bc1650ae20d7c35946b581be0c1430582f48a5b14b456946a589c226f41f4458191820254563400b8472160435a8d1304461a9400546b583a2))) (q (q (ReplayFast.packedGroup 6 0x9f2274c19109d10c9e5658327081524fe6cc81f0897b3c0c4528f04880b17c425e8404927b23943f987c6925b24dc4c881a8833f067c2168a1e8cb324c44e98658925734bc483492994362ecc50b4925885a064450f40a9886202a2490c1730e410e162de8384845f08bc69348c78862231a486ce471219103620682aa923f0934127812c923b20ac350471f959a034438f439187ee0e42054c0a908e1246e41f87c6923309fc58f828089cf0e6c6aa445b8736157a1afc45b09ce0d7a481ce47121a39b23d8cd550f611b66121824104922b2c56688e50db11ec66af87b11ad2240a23dcd9503b502d61cd8d551ad1019623d806501691ade056807a8c1f241473985a31d0a172c30783e11096178c3b98efb1e1611b435b49179262196202cc67700b124561b9835c8ccf019412b4405862e101226dc66712190f4e1e98af907a1064e26d812f0ce2064a259c42b097e037c2594913848609240f9456f91d212bc5cf84e4891b12342b74911919e143a28fc829105604ba19bc3370a3d243e05081328f131e245654615907e1852297c7790a5d1f2e3c78a2d0ed51d9e57088db04151d3e47288b08e2f203c32f87ca8ce7344c33946679c5238541ff86668d7b1e843bc87668ce7122435e448f8ce6064a245c48f02663a342458e8e8d7b0e6c279466d8cfa19b2278c17309e10afe6ba82bf1aed19ae20f87150cd62e0439b46418842190217fcacd05fe0c8417b41d383a615ba32ac82b0a3d0d363a1834c8ae315c41af42c38e9e0b0c32a416b8e2e05ac35e456f8e9e15ba0cec16b0e2e06722d1c74f0b450e0e3a7838282f705ac0bd41d382d61c5c0e9456382d61c5c2b1446982d61c5c234448982d61222100c16b0e2e08020fbc16b03ed05a60b5816887371c5c1cd42378e2e05ac11b45838e2e160a005c717001635246ae4165858605921afc2c306bd24363a78e5c92171c5c6a349078e2e3512482c74f1cbd00ce01d803284171b4445841f98e2e1d3c0b581f90ade12e410546b785860e2435b472f855a357a30cc2e3048218640f944a189421cba47fc2ed05c623fc56785d3083216f42d949039b02352c2af4901945a1e6450c48ff81b6035c30b48fd914a144a2b5c5df0ad523ee4de8931132d210615d8ade8acf159c0ed47259456274c50c4621937a1c922f5c8e7104e188a0bec4dd03b905be565818b0c4105b60be816f02d912e62f58e2885872b4c7a885e11ea5089e6b784b8844b0894113811c84f30a245b98278857f0b0c15f81328e2f34ec1218d3c84972b2c6b08d6d0e2d090e1258acd1082090c56548f98e621bf40c948f780820ff41e748f38ee63bea476c92d126604ba470c78f143d23762b68486810302ac20d8080917f15cc106447988f22c3423d44558516106422a4753865a06d418480d10c120bea3a8cca319421d4c3a88ae08ca726fc32946b38da222fa150c3c3054107be0b581ef0d6523666aa8d690eb91e26056878891af208471a48d5924a24ac09748d18bae10642de85ab16ce0d2a463c0ab08e1230e4178831025d0ae612b82b907f107be37481ee917f2304272469592521a5245ec78d09a610520c3cad30c2e0de40c348b585be0f520dbcacd06062b3412481b685fb02bc05682fd159522ce1bc85df0e5122be0568472915b076c6bf8d948cb3291c43b447388e22d5c2394293959a0c0c14941db8cb2076a243c659090d07c632c81f08b2719642c941cb8cb2072a0fcc65903f1074e32c81d28417196410548ab94ee19fa298cacf02660a2c1b2845085df131c56740e7959a0cac177405181ce0144298407d95a60de4252807d0a2122264d283ab111226520b3c5b902cd1ede52387b6883b107456746558cb235642c28d6d0396094c32a475b92ba1d6a024c04700920a5a02ec04700ba11c2032c47b00ca11c220ac4b7082a12ca454c3030c5d229e36188bb11611d9e4eb87668a9f093c21880a90a9d094e6c184b909aa094a452c7610a5a04ca2a0c5ad0a8216aa3aec2ad1afd180e296875c880b16ec0b340f3904e180a078ce3d1c7e03cc202405b80b603c20d6c1ad0ede06e2451c8330af51d763b0875c80f72b2c196829d00f60a5a44fc07d0a311e2619682968ecb030c06387890eca1de433048038142200a2b5cad3031615aa155c2ab054a2b7a36dc9390db5225e5168892912b2b2c15381830ead224e2b4854887df0fcc57d83ee903b02bc40e488d906e20e4097488b8aee015c1f448898d9e06f214cc29915a51b6e36d886a853315dc14c488795a228b232ccda3063a368206ac65901aa220c68d40d581aa34ca441cd251a4e2ccc689474f9caa394c20e8ace8cc3184c33047498e921d3c09b44f1847a13c43904881959a1b663d287c685332b4c2ea829889b71b5436c812e8443015c26d83e8843b088410e8ade90fb04cc1e1809310f7019c035805f019521de5108b97142d21d620c8ace8c5f08ec317461591ce1b0c30a48738d8622c2405cacd060a0f74178476b90161dac3e74871812a09f2437c41d159d21b653b8ae090d30314434428589de13c43c6422b85062c141424227844e08ac145486b92ba26ec4c9486986621112433cd75057e35da432c93712720cda366cacd05e22c5417b458d95a6174c27c81948b0b16342c28d751aee35b46b08b411abd1ae649c8a188bbb) (ReplayFast.packedGroup 6 0x3fe42286a080f32b3c3048acd0dba01e430488e9159901e629a8a6700f20b7c07f4113958e00fc0a28112857323b427140ff8b12167c3048acd0f160d5c17c8ac70b020b0203cc2b90c122b3430380790eb2138c4998609159a1b741a088e90a6901e607f835700f103fe303858f0b3a182456686dd057213ec3a2848109c20ea456585890b3e17bc2fd878b0e9a0d5c34a82f90a9a2b1c1a0831d0b021dc44be892309921d7c15283c3073e0474018853b0ac20dec23983a707b101e63048acd0dba2b1c1ce859d012a1624263844b089a02cc1b383970c122b3436e83a915960d742cf85ef0bf6296c41983d50aae0ddc18883d7007203fc3048acd00f20f1c09643d7879a0fec08e439d91d214d21bbc07f00d60f5c047435d8b3a2d9c1b1839d06ba0ddc56942b98c12259c4b48a69137d0a9e15382a90572103c20981328cd704cc12b836f07dd117e049866b1231114e2648acf05161134229845f0ed91a2e56687a50a991206240836d0d15270618a887080d301a433543a781560e9a309ca7f0c2629d24dfcacd0c62153222ac36508a91ca62eb872893732d341f549b58ba6185c29f4877825a0ad43b4483589f221dc5cd872f15a11da638d8834889b2b3c3b4844c8cd72b3c03787690cd525be6a9824b1ade094a393c9270e4d24865668309124119ae0378069089918ae362896e846f04bc341862a833b07bc11c8d1b1256355411b866b033913be569837709de15aa4cdc66314761f4a397ca2d143114ce04685328d7f095c1e743af934a25741d745098c12190a234cacd060a08ec35f439b84822b2c12182490a1106760f782391a3624ac230839b0822352c234819d0e5e159a24ec0170032006c24e497f8baa16aa24ccacb03161262200c8e901b90aee4208401057521ce199897e8ca323044cd44098dba17aa203c0ab13590afe1fb887284f70e0c2d240d3897e09ec06942b787ee0ff415b42bb9aea35dc16282bf0576101c20442bd8646194215bc2bd056d21ce1b683f2811f0f0c047813289d7230427546c9918221ca275c6c909d50fb602783ec935f2b444ceca2d13a60f5243dc5290a462b7a1d3c079074d0abe15783f88e8b26ec36e84fa858322e43a242bd85820af409941a5849a069203ecad30ba601f2402c8051e051a4e430899c811f023c43d45d195a6174c349417d8ba205f24d6cacb0baa062c14b47199596175438c41ab8aaa06aa4d5c4c109e624aa2eec60901a217720c3cad30ba6061a4d4c04f07fa1e122eec1c1066617724cdc6d109d524566bf81f091e301ac09948bb9c96168a1d2c3a51229094638e8928845f094437a822e8fa323943d288ba8a1726e454988f10a151b365668303048a1b32353c6750fa10786353836a82cb05940f04991924e286a45dc8bb041503de12087ac81eb03d407b495581a225522a3c4190c85034e069881a89e3208c71a42f7920e196a116ce990459096e12d8546836306c427841b7959a06d40db8b1505ed0826124834883eb07d410448c78bae231a1a4c419069119063208b65129116a65b285a8931f0e5440d44979176125a4aac309034e25524c5c16908c1261e725890692b310ac4ac498384f60a1a4a4c421069116ee4a48e6c899b16ec26688249303010c25f811092ff077c251497d8b7a0254140415b9946056c650497b819e04b2205c321081525e641388a692b3174c2d34943809a01ca208cd4b1aa615744a1440d9d0e3a6a15cc2ab0822103215bc2b9056e0fe2420cd751aee0b14420493d84ae0b92117c22f1a4908f60d7823c92431eec14849139e06180c782490595221a02421c79704c204b23b2c8650eb5186633b872c830f004c00781868c2b1b7c1218618866f032406083368b27230430a40e381c6210c3b242038b26080a0e5c1cb040516562c9859483ff072c2ca416582ca07fa0fac16503e9168e48285a2921724147394907920a39c20e8c1d11215035606a890a83e3366c0f848f59a62241a2f0c5e115a50b0e00582c2917b0e5445e48d9927a2b32434c79912251a36430868c8c37090c30d482992b22b3211ec23d124112b62568acc8adf15bc566475384aa1d4a2b5c56b15a51ec636e88a28d7b030443441a9926e06a223ac23b08e910162ad84048cab20a435e46538d3219522a7c8f50ca509e613c8ac6819b03342a740f381e62b32335c66b0f6115b646c87b0806706cc01944878ada121a4bbc0890a8d00166518ca1000a1992053c08d014d22a60d388a892eb38d47254973852e018c14f494f9afe159a335c94f11b1103620683c283b70b7c13e40f781ee19aa0cec19d03b525c612a832d094525be4dd899892db0f942de887c92d71b2c367812e8fd326dc3f442f7959a0c0c12482f692c70e6c2ae456d8ac60ab42b643af924e26ec1d7496193761a0c4cc46ad8d5a0d624acc6c30add12ce30584b2929338744a4474f8f4a1d3a4a7c94f1afd199e1bc866692af060c09940a989be02a238ec939126e1c72019c0e50065255619982fa929f13546b04749929e121a002c0050e91254e3dd82f08ebb1d745654951926224a2256c8e7095908161028efa8967134c1ca84b2929f116c2b6448d9c2a38a41ff848c876f03ec0f783b718ed253656683dd03d52526718890c928f239c4a2c6df01be07ca4a1c7b1055a35fa4a0c59f0b12)) (q (ReplayFast.packedGroup 6 0x40c4dd85c28207100444c889d0f4a048c5658103050a2b4417682e905c61b7c07a89bb0c8a04dc30c84ab00ea0a1c5228acf108e21244ae887d0d2626843ca878d0e4208f416f83e7145a0d1453b81248b8703a40918acb050a0bb417186df0b8518664dd85c3959e155c4ae861080eb01d451188868b5f0c1c53b86808a9f200c565412395a623fc563812311ce1db22a5c8c1068f1e641054123959e0a1417682e3107e16f42d7410385c60bb4142810315961ac44738acf0d76048c41f87d50c8509964be8ace82072b4c08188ff158d043e0ac810e82072b4c2a5810304ca231445b889911360a1456882ed05c62b3c2ab89bb13a625741a388711342153a2abc5d504bd15562e1882484cb2b4c14282ed05c6155408182650dbe1c2a2aac5d504be2b3a132c95d0dbe26ec308410395a2040c0768ad3050a08f43c68265159d040e516810284cb09943ca4185830a189a2a5c28515a20bb41748619072e152c2ab8555020518662b48ad287db095c2bb83ed0c95129e47387fe888328b432b861881972b3c035809300d2032a1e8c3f707a10fce56780950b7a027a142cad3050a2b1c06d80d70c2d0b6646a815c850b1f4c4ae84f915a6174c4228379137623a417182d90dbe1e941428ad10fa621f43d28ad309f2226445b83f313421da407680eb0c2d0fce2a7887109d90a164588735108e21243088429088221841428395094e095c50b857907e5153e4ae83070a9e21b4340487d945223144d38a7b0a1d21c65208a25143d21163e98ad309f21b7c3128285126221aa3fbce2901e216823f5ce2901e225d2312c9310c49041636f80dd020a18423e9cad305da2d941048ace8a2b14545c885248fa3265c5d789948acf1dbc3e945638ac60ab42b3477586ca0f4a3b8c3f707fa21f23b6c7990d9118fe01187848147028c013812c863327840de83190c7d1da64ae862a8ebf20c4430469d89da1a72353c8e90dba1a9a240cacf01221202203c40715951c9649387248c9f193c29743d186ca0f423acc04905a51d5e569856909da129223ec419051611f20dbcacd0c1206da33dc18b0a25198e331867a876f03540e881990472344c1db8cfe896b036c01c84b48e8b2b3441387448e9b1ac44dd88e70dba1cca3a2cacd0f3212b235ac2490d691cd641f87f68e3f259c4b482f306621ae237cc5ff02f91a762aa869c8d771784548825e8d3b0e5c34e46a3812a0b02343c5d308321a1a1b5c18d06d51a5e26f8379111519a633788f88ccf2b443b78a2d02490456563830502290a7e12e88ef053d194605786b10535192e35d813286ff24c41bf41eb959a1eec0f5463b896e1dd21c0c381070e3a5a07cc6b101f118b65668469165e1c7a2d4c5a90b59186631687c88b031a5c351850488bb2b4c1bc85f688832b2c00f8017047610f21d9c6c513760d620e8c1d11a4a03540cc8cff1662349a077cac70d8e03ba0edc44103b508de1d9823681a70e54069420188ba2b1a0cec201033912d6008876881372b4c56581830eae026c25a44eb89d62b3229ac95d12091336419860c87af0f5c568449f948e2382200c6c30801125e24b8acc83570e5c0d5431b8636133221cc981158d10c641387d086fb239c4bc425f86fa169a12dc42704b5020e218825f01ae020a07fc96901fd103e3f58acc874b08fc4bb42ff959a095417f4363812611321aac9690c950b26022811082bb274c1bd402d87e600b41f441039182103a04fc581159d01d63708939126e05740818ad300ea04140ae8acf09562634258893b0c86027c07f836282072b343cc810282bb24e449b81051596057437082c9159a1e641a086f88593041425584b104aa0b24569415d895612c40ae42c98cd216f4567427d94f622aa122c66706f20fca082c105159a03ac076861715a505c62bc8a1e820b041407680eb0c2e2b4a082c79905f22304563863b15a501d603a8acd0f16041417c88c1158e18ec5694105820a01d40b88243096212ac2d3892d0bae2b2a082c07502e20414566884710c105c6566878b0dc214d43288ac682072b343f587f31182251c563407595a61cd41d2893101be2b1c07480ed0132262425584a7093e24ec3708acf15a228b404f878d029e2184081835506b216f4379844f04fa09140748171059201d20b8c17108721c8412b8acb05ca23bc30c43638f1a053c430427d85be05cc187407580ea09f204fc363013d10fe469850e83b70d9c21f81db07a91cd607580ed15a6185a1d2c0df158e03ac0768699074a2b4c30b43a5926e24e456784ab025e053c3c68363074914d606f8acd11d214d237cc8e90802251456346a1811a08fc13e45fb86ce112a2f7c41f026e1aa439a45cb80d60f8a2c0c3630895158646685cc8a77246c56644e3828617d2193cacb04820c9a155c24105560a0a240c485089d11c62bb80571372222a22ec0d90df204b2209c9d31201103e3c5876a85732b443b78a7f02490a861508aca84b7022c12d41938d86064c32b845c83270ae4476896703250f5e3b78a7f0a390156096871b00aa08621e3c257056e024c48c43a992be1fa21d3ce870b960f842f185e902ca15c42368f0b1df61dcc42583871d350e7e11d830307c90e7600a801104d2175c238437b945610da1bbc92b09e50d7644f851086230c142de824910e10b0612485bd00fd) (q (ReplayFast.packedGroup 6 0x1e344e987a500b62b2c42b402395a2008c2bc856913a60ba2011c8ff158e1b7c01185df1596215a011c37900ea138456889d300b200b4037810306f2144403a84e100ba23fc011405b88ba225a02cc7a5110e0dfa011c6a5004604c4109805900b603ba185c0650a31059e18585f30ab6059a0d2c4f70349130e2cb8599097238d21cec4df015a0dcc1ce446183de1182250c5f10bfa2b7a249cacf0122124c261845088f32a2c43c442980262b3a208c7a50a990fee3ae847a87ef346c49543c98a2a2b421ddc6b715950e9e42688550a090d360f786c518f10bde39f8acc85cf163450c42878042006c14342d786420cbc56f41b1836204b20c3cad30aee061a166ca471262286a161c71d0bb10aee430814f0f2e04b207cc0c511de1a344dd80f8854715641e442678d5203d43734253948e2542104c71d0efa1762023cd6d1b05004e2e984190a7d003e5698acd0b7a011c009800f08ed042e216872e81cb1bf439c40a38fa226644af88608093249c3e84047959a2b4c2de82490ba610641c28541008e24c441a4047876e002c2558c7703de08e45668ad301ca09242e9838509ea202464684a10dd205ec1bb8d590b0a363431385bd0832150456884f9041203f470a81ff1e260b5c77283871cf23a8c77a8f3f1c520ffc2d082531b1a3cfc1db84a1159a09242558c7715a6189c07284190b7a174c1c28209059a0b5c2f985ff0a823c4c27a880915a213e407e8047001607bc11c8c8d0dd205ec1bb8d590b0a38540ff8e2907fe16841bc8ef50a0613fc043804909c216f420c854115a20e1427c80fd07fe385463b81ef04723234374817b06ee3c4c77283871cf23a8c3638f3f11de19f438a86e71cca0e0c2d283e10bc617a40b2857108da3c2c77d877310963a6c74289071c9638d4410893f12de352c41a893b0e3a06840854049809211dc051863e84a73c0c12985770ce63554113893f104238d472585a30b4a0f842f185e902ca15c42368f0b1df61dcc4258e6505ed094e78183b7001631dc0f78239191a1ba40bd83771ab216146c68e1503fe38a41ff85a115a60de42e98e791d461b1c77a8f3f0a26021c27082670546392c71a8821127e089c1298d551ada0aec33942a39d46168c2d283e10bc617a40b2857108da3c2c77d877310963a6c7428e65120d099e1db800b18ee07bc11c8c8d02f60ddc6ac85851b1a38540ff8e2907fe16841bc85d31cf22b341248f3f1ac2099c12584290a8e24fc2b6882108f61fac15142bb8316357a151c4db0c1d042e0858652810f0de42e9805d08f1011e569800b03de08e464686e902f60ddc6ac85851c2a07fc7728419070e174c73c8ea30b7a3bd41fb83fd056e10f447782bb058613fc28183790ba61b1c15180af008e029423c825709c2149c0438733069a0fe2161cd5f05861214049844c85870ff41ff8e291dca12f473282c285770fec15d8ad306f207bc11c86e902f60ddc1d3893f044e360c6aa8d6d0ce60b9c6af43a79e0638a41ff85a11c2a0e1c73c8ea31dea208471a8e4b0b4616941f085e30bd205942b8846d1e163bec3b9884b1d363a14732890685cf15dc33d40fd924e0dea072cacd15a6189c2de80fd01ca038423b40fd8942399475189bb076e002c2558c7703de08e464686e902f60ddc6ac85850d8e3bd45698f3f1b1a1c9c70a81ff0c8613e42768f1315a23b941dd8e2907fe16841c182e711de1ac40ea80fd0cfa19bc37386191a9625bc49f88211c6a392c48383a71cda136c23d84110ce61e3c516861e85cf12843638ad309da0eec4dd87271cca3a8c2558c7703de08e464686e902f60ddc56682490a8e36346b0856d08f638541db8d59049624fc4108ad31dca13b4789800b0b0a07fc77a8f3f1c520ffc71a85a11c960e0c48384db1cda0e9c781850309fe2b2c5b28acd0492106431a837905ce0b3416b8759052e11bc23c4643883216f45668ad30ba614fa313c2491632190230fc7fb143d18663de86550da50eee52389310fe20ea41dd85c392b606422a3cacb15a213b427c8c8d18ee19cc3c78a2d065626b450f80af0ff61fe439644ab8b7a2b3456980db01ae11da250cad3158e2b3406d80d70b7a11de20c89b485fb09542ab41d591de0752037c4f915a62b44037857916c60bf2037c075137a1282031c06300de11da250c07515a6040c1bc84e10ba6017423cc4f70c2e028c01183e887e30fc41f58579026d107652387fc8723134423f847886d32b3c20c85bd08990d4e34c80fe820b240440c876c80eb2b4c17682e306a62b4c47f8ac700ea23a40828a6908010d4e2e98349159d0c9656585d70f110bf6516832485d328b41a9428785160d941c8421f9342266209bc93b072e24a203ac2ed05c61b7c56988ff158e04dc56787a515a20b8c176810312b20e544e984d3043e0de436f807511d215e452383e90cee1cb405784730ba504de5698acf026e0a1c5698137126e24e41b442879326259c3be8368850b174c3d5421f82060de447f8ac705da0b8c36f80e901ca038426f821f159e24e449b893b0c6e04b40a78861026e1e944b483411332174c250847304161c1c17e421f93262b3c20e88b31596151c42b41378ba6097a092c3730c3d040e569810311fe2b1a091c04f043e0862081c12315960a1456882ed05c6040c4e98ad30aae2b3a081cad30802) (ReplayFast.packedGroup 6 0x1d3a166c0d503a208e46898169059a32321abcd611596002c156858a86771e6406a823903de0d34104820b18f10cce057874307650bee0f78c7902d232341ca893b13762b3c3d7825b0f4e0a9e0a782b484ef356410d824b0b29086e0058d590b09086609d80530472035410c8acb1abe14e42ca823901aa0a646a58d571ada360c011829910ce1bd412b8acf0f3233fc02183bf077a0c441e082df03da2b441e789910fce266a10cc13b001a0cac0118cff034e0c2412a82fb0be617fc10c8cff00461e6409286dd04160ef4567421995a606940c585770baa26b438c817f12e602bc15383ed09c20864569818b04ee185c19d4219886a19dc0d0821906de086a14cc8b904d3209c36e874e8277014c11c80d5001633fc184800d1b1a07fc29c85851ab20dfc11d81a706560b4c06b8ad30316185c14c83f4824b33fc28887c509fa13e435c4089882e0492029c05302d232341be834d03de31e40b48c8d19fe003446087990c3609a40e88d1304122554304820b02d232341998acb159e096c56985d5135a185c04d813b011109a65698799069a014c0f78c7902d23234006820904d233fc1ab869c84d310040058cff04162b2c6b082ad0b1616546c18d6d1aae352c4618001126e20d43ea823d04d10df61db81b484d30e94096420b8802129c41e893715a228b42ec41cf84ea046a0dacd8d03fe034429c832d0805014e67f800d036a069c0d78d1303a2002c0298cff035e07643c88169191a0344175820b097e073c40d420b83de31e4460816911d2082c567826910620c42134c6c3191a09a4188837d105e017443089bb0efa1b4a029cd8d03fe14e42c28d571a960ab42c58d6100a508260f78c790cde24e422240cf837a1262029c1ef18f205a46468269074a04b41ce8ad10f7a28b4104400d8732014c0678053047203540058399001a36346c584b51a26346c1bb8d590b0a16544b7824b1a96209c36e88b90e9d033e0ff823901aa002c00685850a7235646ab82ad1a96162c1bf8d61096a03ca029c3990a8207bc63c8169191a014c0678acd1b16344c0ff87a5105214ea2a0c34d0732003467f819901aa150406a800b073200342c285391ab2355c156837f1a96162c25a87451ac115060ff85951b1a362c25a837f1ab225bc12585eb1a9514ee0e88d4b0016355c2c245399abe2b2c005858b0b0a13546a58d568a5f269436887d08a33239429d451594b61f1a283c0950b7a09343aa401b8042006a0a9c15302861ab20eec5db03b913be46580068957011402187c8885f174c21741b195a613bc0d84499825e1d8c327447d8b7a0a7614e807909da16ca19dc29912f5018e19d806281ff03fc5674471959e03fc48f42ef85de027a1bac79f114d0a665698375053107564dd81d487e716f423b43db825a00ec43b4217959a1e6410b421f9362087a1d5c7531142291c498892915a10c4e53f85a885cf2b1c04a84c7060a1bda142c4ed0c12052a10bcacd0da220320dbc8530ba106ae42388e90d91052e124814481c32b343d08847095d029e07080a6828b10641424141945a06e2086c92915a1028671483ff0b41006e00d836d08f9022609a80a1127901be120832d036a01bc17d405d81a22b2c19682550e5202b42eb84df06da01ec02e8089026503fe26383f2811305140268140804f0c7446688c1159a009c1bf8239049207bc63b8169191a052c56787db0d4616f404a83ab12f9009e0db831319fe1ee4693892b11822b3446687c30f7e1ecc3e086e9063a0b346468169047205ec63b8709004e1ba418e831319fe23040db82cd191a1ee4693892b02d208e40bd8c77159a069c124835705e2035c06d83db0355009e28880270112090c11d8acb01fe11c2044c31319fe1ecc3e18ad306f215dc3748c8d0f72349c4958169047205ec63b87030d8a234c4658ad115a614544e9893b143e21c452287f90ff61cc439b89b3130a1a940578ae1042a12645448a7710ca29d2013c187159a09240d380270be612ac12483350646085410b821105ce24ec086878504d20fe415b85b7123202244da8ad289570b4c2558ace804f2b34124894d004e2b4a238c1bd143214bc43042cd89be2b4c1bc8470836f0c4c67f87b91a4e24ac46087c30f661ba40db8313118233fc3d987b9063a1c4c3788675148e23ec566824901be182c35a850704ba20020dbcc7703de08e40bd8c8d036e0b32189c313135606640f78c7711820dfc35a8acc8a2b28b44e9843685bb069c16e45118f5224e434444ff92621a5c5694313935605a46468313033213cc4958d1b1a26137c569837908e10c4e4d581ef18ee1c4c498831289b71ddc08d441188222b3222ac01b08a911760f78c77098e02540b48c8d01a21a8c1f143ab959e131c034844b06ca0f8a1bfcd1309e60fda1b1c96f127d0ba6181895281cf1c6c07342e38c0e266214ec5ad16ce16aa135c9a50755084e4b485808047008c569417d86821002098c28b06c604ca077c6730abd01be0118ad280c715f40be405d95960294031829c80b722dc4628ae08047008c1c9806f0c6e2b3a013c015002213d4135402385c60bb403780230ba621d42d3402395a201bc0118027020623fc563837900ea138402e89d30f4a1b7c02d8acb10ad0176096805d0ba5016649d88870a7210da011c06f11fe2b1c56886df0046))))) (q (q (q (ReplayFast.packedGroup 6 0x108425b898e86df2b2c6b082ad0e910db61ff898686cb35a41b1c2ad11590d5e56686dd0add0d3604a8500868f1e9450b433b8b8e16d429f41df9c3a077a19cc5bf14fe10a2189cacd1066125a17dcad30a262d940d142e98c0e264a16eca3b150a268c48842cd8b7e0c4a150cacb121e0a82162cf0313fe3c12154c3790bbe137c457420f930e083c25c8e3085331cbc56840db81b604b2143c0ab083614ca063c0c7019221242754193832624ac47a888308c109de4b188ad037e09c6156822084d33234374848884cb24ac11181688153174c1bc80a884c7106411942478ba60e1211cc60905f908ce2ea824108f908a646686628443357c22d421b959635841568d69122905a60b4892b11ea220c4c54219821a0dfa109c4e709e5014e2c1805280af06c40da85850496015a0bdc10d02f5083e72689068417393448542099046130a0f8c8231c6d07be41084c283bf208471b41d19b0207c20dfcd8108f506ee0e88d588017074400540d581aa355a0dac0d51ab106c606a800a82d705ac2ae41ab82d6157a0cec16b1aa9064e0f784c0831f07bc11c416982d21302067c88d019d04c60988ace82cf03042204149833a158a073c0e7159904f6417837482771e4c0d5413985d22b32092c7a50a3104862178ad281f71b5c10940f389c62b1a06dc3990969035e33b825d027a1cc2069c25d015e04e439b40cd898a059a03ac36d050d01be51889a7087d017649389a505e6150a029c58500a5015e49f81ca80a70d8c0e540478f1e28cc4938a18801b1e941294005800a035411c81ef18f2014c002800d008d014e56688c10f1623a436184e480a32b2c6b082ad0b15011e06a823902d232340e88d13076e1774037402788021e2c4de81ab1092064a002c00d001600140068053004e352c06b81ff01f63632013cacb06ae07fc2ca8d8d008e3564069879904a62b42002cd570b0a07fc2ca8d8d1b1625bc02b8005004e164c0234027800a017400288c1008e009c6af8d6d1b0635dc3cc86c311ce1b2441d883d10b20f7c06d87ff083a0004182805110e6033438d405d8f32182c4608c8d0d8626f430d816900ba2b2c6af870b067235b442d8d771b05014601c81bf07420142002cc7903de08e44d5837706fe33fc06f84bf00860c2421c81a718f207bc11c80470c52357c6b68d831aea063c162886704e2098c002817b191a25540a485f90c0a210410e855903f5015e0238d8b1b1a04840698d5f1ada360c6bb80f302d208e44d5805719fe239435386dd137a216c567807501ba0ef2090cd8d0f32094c56840f390ce1bd46c68d8b060a323436e88fb01a22b3c3ed84c9012a16f409083e281a703cc069410d82d208e2037c79904a62b42013c23b00de182c02e816903de323463c802706fe23a40cc8cff07560d1a07dc8b904d103ce0e083050c1218bc4de807481a70dfc06980fb0471009e068823b060a182c4b88027037e24c4568890115a613e44c140d780a6352c006821b0a72102406b878f1262291c08640db8ce21af206bc23b060a18b46468169047226ac1bf8cff0466036c06b81b081a717743a9837f19fe0662037c60904760c1423a805d06fe05a40cc8c8d00de33fa02ec23913560dfc1148cfe80a7362c0ff835701e6352a006c00d1b1607fc029800b06ae16146ab8d4b0e89014e56680d5047207bc3c58c7911d21b0c46084e4808f2b2c6b082ad008d009e0dd862e801b009c029819901aa06d4013805303320354006830500ba014c0cc80d50016034c013840881a7352c6ab85850b2a25bc4d580d51a96355c0698d6d0276357a069cd830dea049202ecacb1ac20d5c196823b055a16546c18d6d1aae35646a589ab03de0d3463c80d300b906d664681691356086c6ac859512de092c6a58408830b2b2c6af84d5008d050e0a18091023501763068831105e21843ea805d13761f4436987110a2104ee1248305024a0aa413240d38c16128c06981bb06fd049618287d5159e131c04a845d0b7a04861b2844a80af17741bf402780a6066406a800b001a36340ff821b0a7216144d58d5702d2352c6468305047603440da802705ba344c68d892b09e5009e09281ef18f2009c1bf820f037605a4646846900ae12a411083a506e604b202bc34d02d2323402b81bb0f2207bc63c84ff024204b409d89970e221734568413b86e61a92092c169191a0e4c1bf871b024311645674053801a33fc184805312760e5c1c9813b043200341c98cff03be0e5c49d81210726077c3cc8209072e1e6449d8cff024a05a464687d508120e9415a8507159d049611c837f106a061415a814715a228b409285d88413082c11c8169191a1f5402e820905f5082e1cb893b06fe20d427e41219596357c10580230612010c0b48c8d08121f5456784c70a0e025415a885f0242046a105c23906ee03541bf82990a72352c2ca8d571ada360c0c78867048e1b443be820a848f31e4002817b191a03340c382b4843308641cb833b1ab2086c2ca896f0812352a10ccacb04ee0e5c49d81d11a2620d427e413b9b1a07fc166821b0a72091c09d8d8d03fe14e467f81b50f760204567413b991a05a411c878f06fe069c19582d307ba061427c872f15a1014e029823901aa002c09d836f19fe069c10c86090d3a2b4a1b7c37f1ab216142ca824b12de352c41388b90dba) (ReplayFast.packedGroup 6 0x2304174813a83a71a641a6826f1039047e56386e70d36112408f888f0512268420d401d919a07e200bc0170039068e56386e918ee074a0bdcf031e0a145c50085ee82770e54516878f08ae224c24e866a81bb233423a40a58f760b4a042c17b038500b649d83ee804f2b1c2668acb04762b4c2ef8ad113a61e941bc88e90d8604ec0138a2d01ba224c424886112021df41cb82f30c22138415f8473005a029421e83c302660b1c146822b010a068a13cc36d04f207c20fcc80f0cbe159a0e9c1d303f209e613c8e2888eb1e7440f4167805a01f40b344719cf20e1c32d446d8e2a1b9a234c9d301f906ae63b8ac7191a1ba40d543df9cf20f7a1c6c779071911460ce8d68884b2b4c1bc85770a2508461088ac682df0cac0b742118d360842207c40b10950ede2da83b683c3249c0f0415d881a03f40ae8b67048e2b4a206c4f913a6091c56943818afe0e02205c38708190ed64dd864482bb01e4493815c866b03843d28335095d068e0d185910a250e9667f8c77158e1ba40b588ad129e36340d585931ac10e3e565818b065617544b9437d910a13ba13bcd4b19fe064c6a981f704ed0cde4b2833684ef352c13b84f286e720fc25643619376117219cc8c10f32103a098c41902610cd6424849a86472b343a58410863f230436883b510c10ba636e8814854319dc4034047839201744f0804684e31aa41ac40e981d20dca00fcc7704e22b1a00ecacb065a08ec00e801f0a9e2c9c150426998ee09a456342e3880624d446c4271991a1ba407741d1922a09c40e840f98f1603e2166c6d101b90b16565823b08150a764e98224838f109421381c68517181c4db86d111ca0a2c4db86d1102e20f441d89970f5e256c3d38631091e1c34207428b8c021f1c1d6879f0f4e0ba417188ed0e0e1e6a13cc3611c2908be52389d3126228b418f41dd83ba0e942794225945a1e3c50f42118e7609e2103c95d0fd10786532888883bb357c6b48acb115a08bc13b41c3831e0dfa0e0cacf01221214228419589b218140ee40b193a61cba004ca8d001102261b38ad10ede29fc4ce4083937a1b14336404f88da2b4c06d8acd011213dc27a83dd009e166c375404f95a6022427a84f7159e036c566837d01b62b3456985d308da2b3c20c81810aee022456884ed145a1dbc27b84f507ba13e456580830a060704569808901b62b342e9846d159e10640c083790aee2b442768a2d0ede13dc27a83dd09f216fc16685ff032a013c06d8ad3011213e42768acd09ee13d4568876f0ba611b456784190302140c16685ff032a15dc51680b1044a120c23f857701b62b3420c85210a5a0af402a808b08d102c6145878f143224ec4d4404f8dda0d9c29285290a5a148c0278acf0e36022c226404f8c7a21ec26584d109022294058804f07d5070628e87b50a52148c1b381c1145a11fc15e86f9044a01543c781470e3a28620e0c6ed0b0e0c1417a419595a228b43c78456830317cc2dc85ac81072b4c2bb837905f6084456980db159a022456884f709ea0f7427c84ed145a15dc1bc82fb01060c1414840838302070c347871b040e115c49d808304ae0e3a044cad1159e2b4c2e9847109fa061c0ca8acb031a20b40e080db159a274c14a8088838311c427e8acb105a2b4c2e98195031a15dc25280db159a0ce4567841908da11d40e08609053a28b43c385b904ba0cd419181e113a61dbc1ea82c507ad11d62388a2d13a610da162c367058902264308147011111c62368acf048e2b4a236c0db04922b32235cf1308d911a62638296858b0b14301445d8d8a1c9a22dc18d05f5111e34184fa888b3b941864441897a055c3bf41bd8db606f214cc4f9053110fe3c782528873124424a8ade84470e4c0b2417b82d2088c0bd44358bda3c22217c7730bc910a674285c487933a1474e41b183621612005c00b0b090f0679f85e887133cfc1c443939e7e15c2185c0990a09022615a808882cf0c2c56940cb8bc223f2062c0c502cd017e02f806701950d5e4de83c086ab20b41c941e183c22b2a19dc41906750d363658354827b0d3456740f98d662b32063c0c71599030e474813c8183030406180f8850f0d5c566423f847e0a1a092c125159905ae0ce816a81f720e407d419d832606720bdc17b12550e861c185b086e3111c4bf42c5892621ea003c891000d0a5e1d0851c84db12dc3ba40db8852036c56984ec81b71ec4162835708522b4c2e9840915960cac136818b0ad6095423582968113022406d42c588520d5c3044051801601420e6c805058a07341e4430b82660dc4185442988122b2c27e86dd0af620d4417875e855f0abc12b43578f4a0d5a20ec9b3133e265a1dcc9d50771105626983950829106e40282c515c1105e27b816c88071e94523892887eb02942428536856324ec3c2415f8a4e0ac40af4019802e006407843e3959e093412c847087bf2b3c7328387117d0f267818f05100a1b9c4ff867883c321fc0f043c189c226e435243bf8fda1fec50f43b78b9216ca12fc4f913a6097a1d5c79707b50e964b1836284cb346c13243659ac20d94565421b89ce086a105c90d04150e861e485bf0bf50e76493852e872729fc29a436d89e20db20f8ce1d03e10d962738364841f139c4b141f183e2083a1bec08101b50dde12088d086eb36340118d8a868f15e42b4834686e7)) (q (ReplayFast.packedGroup 6 0x1cc3c2406580662cf4567840d158e01946c6810480cb00cc59e860b159e057470a8ea318ee063c56380170dd2323404281b500ca344c1348083109611c405381dc810731dc0c78ac7002e1ba46468085036a06c40198b3d0c162b3c0ae8e1503fe3b941c38e791d460ffc77a8e65087e38a42d0853d0105029e49f84f3014d077673281f0810709ec48181dc80cb00cc1818b3d0c162b3c0ae8e1515a63b942e983850b7a2b1c00b8ea307fe31dc0c786e9191a02140da8ef50446352c032896f11e624fc42581df08e239944c340658066069c569857718ee063c56380170dd2323404281b5036207fc5678ee506f210641c385d31cf223bc30586c51d4617cc2ff8b3d07fe3bd46a5817712de24fc0f781df01d20f842f3817302ca0e4c0e98f031e0a110c28b85290a5a28040418e290a7a082c0328215057a13441f5422380662b4c56785d3167a0e1427b840d158e1e5c218800f07b6051c38e8437145904164738104818f3bd41c380c71dca07f4111426587c2212c111423d90960e0409141dd87c23a040ee4033958e2b34361803283bb1c8c091c2050bce05cc0b28393088a07e2032c5771cf20de428181230916019432d84e1109619f438a88f30dce179c0ee42339c2a16ea016cd4b005a09da111c8f3085e07760ee81d3044508c619a8acc844f131418b855484270dcc56641958aea0cbc0ca41fb8432043413241f99e1a11aa0eecf0b0711074e785846a833b3c4c1af41739e260f020b7cf1308cd053645d842882770e0c21440e991761692063c8bb0b6102a60ce8226814f139c113409b921a39ba04cc2c9158d01ce12e8215054100b601681dc80b31b0c253404d82de2b2a019c339159900264e38008805b0214109401780662b2c5678ad3002e1064119401795a22b1c0168acf009a2b4c0198acb05520164074878f13a61cbc49d82070482175400b88950131016e4e986d110fa0d0410f80e503f10166563802d159a1e94063403380662b4c02c8285159d00ce019802d00b60d54568405b805a00cc4168acf15a62b1c2e984df06f211cc057834d15a2274c38e8437145900ce0168acf009a01640748ad30f2e2b1c56885bd0492274c02d895d051a00cc4e9883f01ca01ca019c78f10e21cbc0718865126e1d9443080e512d629ec0a386af10c60c2c10f834515c2237c46580330df60f9c379837d04fd016e4e98249015219641bc82bf028900ce01987bb0d9901660168125158d01365688ac700b20134466805b05d200b403c859f0b1e166c2ce8ad313a629fc06e8a2d0ede026c1aa878f044a10dc0a089370fb222340e9866081371e3c13782248133137c056801b086501ce4e9895d0da221f43d2821f10e207e2026c02d15a62b3c02d804d0b3a166c3cb8acb014e0262026cad3159e00b42ce858f0b3e0ba402d85f30bfe010402c835515a1010601987970d0e02a42a284df06f21eec096848508fe120c20b8257026608c4026804100e60fac0a684d680b300b4568807913a62b4c174805900b6005c2cd878f0e5e24ec2c7859f013628b42a4825706f20fba072ca77150e29d204cc033047a04b202cc02d00f22b444e9805b0c16167c2cd859d0b122b3c563813b159e00b42ce859f05d22b4c3cb805b15a2274c30583030b1e17cc2ff805900662b1c22c812d029e05cc4a0809910c60aec072413b8f1e038c51682250e5e152438f8a45127624dc4b5807d027607ec3b2821f012601a453d8a7700be09fc1a2831d07cd07ee1748ad304ae0de41f74059860600cc3cb86870152151426f847f09061eec096848502e6105c0998433008208c402c81fa851b2914285413b85d200b42c7859b0b3a2b3c56986870a8a137c14684850865016e5698acf005a01e4192813b159a257456386d115a2274c3d28871043e016c4dd861080b72b34368887d12ba22041d688eb11b616bc02d413b805a163c2cd859f00f22b1c092809b15a22b34569813a818f104c063831e864b2b1c154812515950ba6568802d00f2196209cc5bd0272109c2d442e3934e28a4287402d959e10645638acf15a600b42de86d90b510ade46682b7125109463c78a2d119a19543de825110c20ade2ec86cf0cae1e043f18566853320c4369422b8caa1ef438e80e4842f062c2bb812281cb26ec47786c50d621f44369866f01ca18ca016cacf15a62b1c56886d90456085c56585d5112a0a642a7860904ae1e3c51685bd081a004c016832485332b1c194402d8a9200b210bc22b158e1b6456785bd15a22b4c10b8609145a1e3c141839905310a263c78a2d11ca1b4446082890a9624a441e85d90cae0e2c3c04299881a0de4141854908450a2649b893911ca1b443ff4049934a0122141c45908ed085e563821682ef0adc1e38177050508ae5638289159e2b445698a4708320a2c566822b0f4a2b2c11989508517182430583a90fd2170c129422b958e2b34145822a805b14340168298858f16f4120897f04660a62144cad1159e2b4c56385d308321b6423e8385081a28b43c788350a92115c49d80a906f20a2215fc4f70c2e0ad4211857904490a3656985d3026e21d413742898846185a137cad306f2137c2bc851b04760d745a68065009a0fc211dcad306ba0912097c38d025d08ae3d28403125e0b8c566413b93a61e9409d8ac683f31e9402d87668277) (ReplayFast.packedGroup 6 0x2b3c73283ff06da14f400780651206102c42581fd047a123446e81ab003e33fc19581a706060a42041c0331596090402d8ad30baa020c4a48ace8107363402d8033159609045688d4b15a617546b08ac7002e1ba46468c771d461b144dd8acf001e097c2ab834b09ea21bc213821f1332039c4d389a501de28b43c7849f143e020c52280e280b72b1c02d80f70c160e8a092c241096e0f943b8826d07a625b41b388f7110e15640ed88b50556133c0b0802b05c903de56880f7158e23a43d289d3145a0b3420986b90e8d03de02d803315962b3456985d5159e03dc3cb84f71179016e00b800915a231dc0c78ac70dd2323404281b50066092c0d88d611a96193456582ad122a080c77a8ea30ed2081c36d86c508d2269c4d08e2901422b3c732886b1c2a0ffc49b88d7130e016c56386c510d60c8c49d820700662b2c1208ad30baa0cac1c789ad02fe11bc1f6405b81de253c29e890300ca102c42581fd01c6178c02d8d8d11ba12341c0820503a605bc0b2819d1e0e3b94186405b92ba274c3d2887100b5020e77a80331ac231dc56380170dd232340428d4b0c9a063c0da824b15960ab448a8e291c2a235c1ff8e65130e06c410180a1159e253c29e80651206102c42581fd0bc623742468381040a074c0418f071dca0c32071c9bb0d8a073420d83b311c61aa423640a5870e1c8c1868e7906da15cc238820d045a10d405240a9870e1c8c1868e791cca0f7c1b68573086a11c411680a591e6179c0fc816a810f082c481806508160992039ca8505c500ce5698033159e01cc1428acd0f4a084a039cac7002e04bc362803300e61ac43b48a910db626ec43589a710ca24dc47783b300120d4437e833706321a340c8875b0ef221e40958ad110e219fa039cad100662b1c4e9807306a61c7421b8a2c80e702a4270812f006611a470a89d3158e1b140ff83ff1c522b3c20c838715a6174c73c81f500e63a8c124814b1dca28b43c7885d106a224c49d8e65010e02941228867024902a677a801711de2b1c09786c50cfa1c543738acf00e600cc0f882491dca3a8c73283871cf207fc71483ff08d2385463b818f0dd2323404281b50362352c4b785950b4209ec1f085e301c6344c13480a903a200b442e8d8c83e323bc36283530caa1c740f8899281c707d40398acf0066005c5698ac70296274c47780e3145a20d41df88610d560cf20fac12f00662b1c00b86c503ea1ac43b489bb10d6219449b8ad113a614d41d9800906a209f419b821483eb07d45684215832221c20ffc7f114ca245a0e8c3871cf23a8c22e8e651c2a09e40e841f58066274c0fa893b086e28b20fac033025e1964569837913a616742cd858f158e005c36280e3145a1e3c38f843711262194430823b0d5614142708351133107c64cb896705e6064433441d18a7a11c4481884b1d0223cc39181d3061a05bc783819d02c905ae0ce816f02c904be5678ad300e6182c3cb812f09ee22f2097c0730c162b3c0a58ad2824b3bd463b818f158e005c3748c8d010a06d40d88d8d03fe168413d83e10bc6352c4b7893f11ae261c32d884b11e6074c0b781f5033a3c1c18687231d02240c29e83a5005a0c0c24482f51a25041674081d30e4605bc18681f51e0e0672041c16f033a07d2039c033024a2b1a02cc42d00b101961c383a080672b1c567803315a6174c36c834880b31fcc09740498d8a2b1a019cad3159e00cc27686090d16090c123403395a2005c4778ac70066182c3628ea3159e0ffc63b818f0dd2323404281b503620194145804901ea0ed47148e651c2a1b9c04185950b4208ac6a5816b158e00cc305806504562b3c59e8059081a01cc6c6810480b3005c56380330c16019473283ff0d8a012470a828b1c520304041805911ae261c7518acf0a7a05dc1ff8017158e00cc30580651cca1b140248e15051638a456788ef01ea31dc0c786e9191a02140da81b1010616542d083b50dce2cf405480a682d733fc14484f303ee05ac6c681d104ee14f40ee89030816212c05341779206103a02ccac7127e363408289d500b102a6563893f1b1a103408240a78a7a240c46b81dd0816031a041cc77031e2b1c3748c8d010a06d44b78d4b04a1019656380170066182c3628ea3167a2b3c1ff8c77031e1ba46468085036a06c477a8ad31cf2174c1c3841902ba0e142068ee51c2a02a45678033167a103456380651b1a0412032cacf0066182c7518ee51dea020c479884b08e2019459e815d1c2a0ffc63b818f158e005c3748c8d010a06d40398223087e344c7328e2904d2261c05388d6815333fc144843f145a1e3c41a80a91b1a38a40b8893b0b2a24fc2d088d701d20f8405285e302e605941c981d311e6212c2388e65130d029656985d3002e23bc5638f031e0a14b412284e10e2a19f43734083959e00cc59e840d158e020c6c68104810701940198303167a182c567815d1c2a2b4c772837908320e1c73c8ea30be61e5c1ff8c77031e2b1c00b86e9191a02140da81b11dea07fc03984d50862088c21f88ad001e344c7328e2904d2168413d83e10bce05cc0b2839303a63c0c782844309e614a405a8d5f072208fc16b80a480e700cc1818b3d159e103456985d3070a16f42f985ff158e005c3748c8d18ee05dc01684891a2610fc3c78225106a04142bb81a70fce1fd449d800f05a6))) (q (q (ReplayFast.packedGroup 6 0xde44e98a2d0e5e0894449893b0c7201f411d818d04ae138415983d30e3e18ea024cef51cca3b940524007800e00cc5658acf083218d200fc32f0df10076011800e800f2b44003865880131b140ff400795a200cc5658003158e00242668313003a001c5678ad306f2134c46385d508561a143cb80cd072222f424187bb09ee17dc17f84d6800f00240038ac6803b2b44001801f15a60de40048ac7062600cc56582410baa2b3c3cb8419019a0e4400e8d1303160cac2bb8187009a018c212827300aa02e410e401d802e09a477a8ea318ee063c56380170dd2323404281b50066092c00484cd1b1a24fc71487251c2a235c1ff80031cf2015c0508acf070e03a477283e11cca261c32d884b11e6179c4e98a7f009213cc4668a2d0ede0894397806f06ca007435c8a45126e14f44468903023e041200fc009158e2b44003c9d301ba28b43b782250e5e050449b87d9111a198407d82b9000d00260198acb048200245698033159617541a48ace80132b1c1d18ad300662b2c2ea82410012007c567400995a2274c0048ac700662b2c1208ad30baa1b141bc8065159a12bc19182f914d21f541a3831d159e264c2a1870f06ae05142de83e508a602ac025861680cb00cc6b08c77158e005c3748c8d010a352c326818f036a092c56582ad122a2b443928e150006196471488d707fe06c410180a11d46002473c8ef515a62b3c73283870296089c1cf89871dca09ec32d83e1109623cc2f38ad10006196456980331596175420c83f504ae0de41c883ff1c52274c6b08c77158e005c3748c8d010a352c326818f036a092c15689151dea28b43978027112624ec6c6824507b222b426e81d100b73c0c3bf850305890026563806500662b2c120805b15a600240198acb0482175400f8ace80cb2b3447486c31182139202dcad300662b2c2ea8349159d007e3d6879709ee22f2004cad113a631dc0c78ac7002e1ba46468085036a00cc12581b11ac2352c3268acb055a24541018cff0356253c10481f709e628b40018e791dea3a8c023822f1c2a38a421b86b903be0ffc29e893703ba05f40a68d8d06de123404d8e810792212c0fe8acf1dca02a2001cad100062b3a003ca2d0f1e06b2001c00700662b2c00f828704aa000c569860b0f2e155c27b88bc800f2b3c563801f002e1b145698033000613341d78007001203d41da8ac70066007c2668ad300062b343cb860b13a629fc02d84f71179016e56680cd15961e5c25b8421032a182c12a83950baa0edc02d832107f20f4c1b38415117a0b54390869102e9016e566839515961924075878d0f760624390816d0d8225cc0f481e70d7d002656680cd0f2e12dc2108acb032a182c12a83950baa097432480eb01da1e343dd861703121c8436083b7053e25cc0f481e7055e0f32003c9bb0d8a274c516878f119a1dbc11282b9003a1f3c3b587e30bdd000e568800700662b2c00f8017050e09545638acf15a61754001828b04be155c004862509ea003c09c4003802e26ec56386c5003e01940398007002e2b1c567801f050e00cc5658c770dd232340428d8d001e000c27983650912344c19581a70525000e00b8ac718ee063c3748c8d010a06d4019824b127e007c14389bb0d8a016c7818f050a2e280420f83b3015e099c5698f031e0a14ac0198acb04aa175400b8ac704ba2ddc0bd80030789016e7148ac7002e0d8470a83ff18ee063c3748c8d010a06d4019824b036216542d080071cca016c567406591d2183406187a500ca20c405188610cd1020e29e808680e70ffc7148007002e2b1c7328acf003e31dc0c786e9191a02140da80330496358456581b119fe03741148a2d09e61e3c466876f03ee114470a81010f9e086c2ca81ef00e626ec36286e702f61f741da407380b601946c6836280cb26ec362860d01860a6202dc8d7130e3a8c05340098ede1e3c4668a2d0f9e204403987cb050e09544dd86c50baa097c50f8a450fc61f7c32381170cfe2a0c333400780662b2c00f8017050e095456389bb0d8a2b4c2ea834f037a1da436d86d3134e268456888370f422574004834f0d8a1544438861301ca0634183867f1192238c1d986470ca21f5c003401f958e020c00f860b0651007e56383290066358463b8ac7002e1ba464680851a9619340c781b504962b2c156891500ca0e7470a80830f4a2b441298e2911ae2b3c569879707fe16f436188e901ea0ed437381b1040602847328ea300b609042ea8ef502060b6c16882eb0bfe17cc0718ee5010e14f44a7801f031606941ed8217064e109c04686a112da11340f681e302c610e2071c033159601943d28ad104a60ffc00b8ac71cca358463b86e9191a02146a5864d031e06d412582ad122a0e7470a8e2911ae261c36188e901ea0ed437381b1040602845678ea300b633fc0d5894f014f14f40bb80a68107016c0198acb04822b4c2ea808312922b3a041c0331596016c7728ac7002e019436188e901ea1e9463b818f0dd2323404281b5049606c46b08d4b0c9a0ab448a820315a23bd4751839d04a60ed45678e651c2a38a405086e711ae0ffc043853d129e22b40d5801f1b160dd44548cfe80cb016c63b818f158e005c3748c8d010a06d4019824b036235846a5864d15960ab448a820315a23bd45668d8d115a0824041860b05160d847518e291c2a) (ReplayFast.packedGroup 6 0x385429e820b08e2212c0638f031e0a110c25e877f0a520c0401f8155012a046a013c055159e2b4c568804b145a013c6c6800b15960aa4646804d1a26012410c824b127e043402b841900ba001c1ff8ee5001e3bd412a85d703020e1c73c825f06b6127c3bf8e291cca009a025c00b1596013c567800f01022b4c3cb892106421eec0218d8d1a260aa46468049049624fc20c805d000e175c1fa8ad104aa060402880551d4610fc04b804b09f203f470a809e812f28b43c7832104aa10642eb8181044a04dc17084f906760b5c1fc8559079d012e2bc8ad306f2146c1ae85f7033604cc15a812d00961e0a020c6c50c421c1447d400b80aa002c1468acf15a2003c5698a2d0ede1e3c32a84c70832174c47786b11376026c59e82510f2e0de404b805515a2002c5678ad304a2003c020409781821e9c1618147019220ac36b891d12c207541ac89930616049c33b893b022a054c0ac8531012e0b2c083878309ee065a04bc4c7012e026402184ab0f9a233c42787d708f20d1204dcad3159e106402d40658612010c13081ea808316f4173828280172b3c02a8ad1001e2b4c516876f0f1e131c20c800b00822cf40328ad3087e0de42e98a2d0f1e137c239813507e22d341f4840d11250196206813d143e1cbc1b3871d0f6a051c36b86ab10a20e9c1f987cf130a0d0c1734041959e2b4c20c805a801701540278ad115a6174c5678419001e28b43b7878f098e36347518d13019a1e5c1bc80a5167a17fc21f8041191a0864024800b014e2b4c2e98a2d0f1e19544938179077203f434a82e10c721a0c216841d028e026c03240a79c2a027c49f818501020174490840d012a0a3c1908893052e21ec17d40a5959e2b4c20c805a813f39947148ad307fe033402183091b1a072c05088d7130e11c442580c71e063c1422187610a5a131c04a85bd06d204c408d81550239026e1478920812709d4049404d9ac22b2c0268362804f3a8c2d0836d0276196c1f08026812700fc1fe894280ab2b3c569800f09da015201dc98b007502364dd844680c7070c689848900c5015630483050a12092402a4073911a1cf2037c4ed04710196493837b13aa05e456588ef0d2a0b743c7810b0a3e24a43558a41148a18e432e836a80c713cc05a405d86f20e4202dc5bd049216a202ac1c705e1013610c8d1319fe13cc4c580b480372b2c12a84df0bae0eec00d8132801706ec005404983f606ea023c09308be027c48f401f870e39e429e836d003d00ee1078363044206fa00fc4711206007a019c9bb0f5e1df43d340278bc6212c479817303a60e4c0b2401f90963a040fe87230245005e39d827080131dbc0a0400395a600cc565800304c62b3a001c0030f1d001e2ba801e8007000c56980331596175463b818f158e005c3748c8d010a06d41258d6103620904003803b19fe13cc19481f708a2182c2ff85f304363a8c1018acf083200246a58ad1055a05740d5843f1c2a253c71480a111ae14f41ff837904160e44238884b008e000c5678387000e2b1c00b803b0652182c0048ad1087e0ffc73c8c77031e1ba46468085036a00cc12584f319fe07dc10d81b1040602847148acb0482057470a88d701d20ab46b084511a9606ac4a7853d041611c4751884b03fa166c01384fd1b1a344c0d1809b1d020122023c38500b6031a004cacf158e005c003803b0652182c3628c770dd2323401984f319fe3a8c4668055009a31dc0c78ac7002e1ba46468085036a00cc12581b1007613cc67f81f70436080c001805504122b3c1c380070652182c3628ea31cf22b2c6b0859b008e228c0048e151b1a38a446b853d07fe13f4074820b1a2611c4243884b091a07f404d8e81009101365688ee5087e018c6c68e6500b900ee0038ac700662b2c120800315a60134567841915a201942de815d06f20e4419482c70bfe17cc1cf8303003a24ec1e3823f07e600ec1e7855903da0aaa032cad3159e01340198acb158e005c1208ee515a2001c63b86e9191a0214414860b1d461b14129801d09e6399446680631b1a01741b284891a260cac0c384070755018e51686c511d2188c061883110c20ada02ec00315a600cc56585d508320fd41ff8e29070e39e463b818f158e005c3748c8d010a06d41258ef5127e015c050836d09e209ec23883e11096048c063872312263a04108823280ab07dc6b08acb010a0d940a48d8d01b6344a026c007158e00cc5658017000639e463b818f0dd2323404281b5049635840d8859b159e0e1c0268d4b15a20ab43268915040601540268ad1158e00cc5658241159e1034003858915a6182c2f885fd072a2b3447486c3110214540a8823101c2212418e82d902490156751800908d238a40508e1507fe13f446b80ef01d2253c29e81dd08e2212c0fe80551b1623742468e65013615fc024405580060e1c563801700120ffc73c80331ac231dc3748c8d010a352c326818f036a092c56582ad122a06c410180a11c522b442348e1511ae03a42cd84fd01de253c0ee84711d46212c0fe853d1a2609a42798e6512063a04024848d06de009c6c6404d80062b3c003859b0b3a2b4c0198acb0baa2b1c414860b00121b141fa804d15a6000c563860b06f21b142cd859d00662b2c2ea81e1067e072449389a504d60ec4463805d054e13a43db857902cd0136568808915a6)) (q (ReplayFast.packedGroup 6 0x12e05783590e6e138433b846307e1011e0058ad10a0e0c5404a84c700860f7408d804f005601940e280af01160d62014c00b00062b4418a897d0a0e02542638043159a202c03783dd0bfe046c02782d3016e02740158adf00ca15640a381c511ee034c516893b0cde1762012c00300162b3c2de802500520f8c4e081d8804b000c0058acf0a0e16f418a84c700860224012804b04b20f8c02380868117138423183f08113002c2de8003062a02542638043077a046c36c806700fe021e4e0825703ae0f3a025cacf012a16f41f1807e802b2b3c26380950b7a005201cc043062a2b3c0088095098e141c26d40218072112a00ac02108a9004600880150095002618280090d45001e56680070005017602e8086808f011c56740658086019202cc33100b1020e2208002810303e4566405b80ba016a03ec009062100ce0198acc80a7014c050402d9a26122401640098012000a005c00b0005007e02e801e803b017400e407b80ba0dda03cc05d048d003e02e800e80270174009407780ba16a203ac05d12fd01ce02e864080e3017430e406f8be60c6a02ec05d159d01b603f88f080c702542de8305058203442e5405d8006131c02e8ad1000601542de841900c609241828095058200ec01e844f00d604cc18882ef007e01b4015811b07ba0a7403b80710af20482036c05500c609242de8003060a025420c844f00d60b0412b813d06ce0c4416f89af14b200dc3f8805d15a21e3c036403b80aa1b84362803a80db28b44e980b102e20ac2032c2b50f761e0a031cacd00ba2b44191841280c31ddc0e7403b959e025401d403d807a113a02ec061159a0174565883f08210186567828515a500e603f803880bb2b4c03c84ed04820514567405791ca07ca02ac00b000501464dd8270809f046c3a18110809b0c143f7404b959e096407f4049959e170414080bb089d00f6059813c807704f401cc44f005e01ac38040378966000a019c4b30005009e0b48d1309e600ea00dc7030035005e0c9864d016a352c00b8460803700f408740179a26002406d8acc80170a1c004c0070c162b3c00380df0829001e00380090f1e2b444e98a2d0d7202c449b888d14fe1ed41b38acf098e005c0038ad113a629fc004878f016224dc23487b506ce24ec56784c70dde28b435c888d02e20f5c56983790832002c0e08073114a116c14a40179596033c4b486d70d560c2c2a9400b959e131c1bc841903822294065807512ad0026569800715a2274c51683d714fe1ed45678089098e1e3c2b4839709da10640db875706f201f40e0818d0c06095c452855101f606843778909046d001e003840915962b4c56780090dba15ec417883110c220d417e82ed05a222e43d28ad1145a24a4085876f056e12ac2bc813f06f217dc421400995a6001c36e8acf00de2b2c2f54007860a3634005804f1a26009c67f819909e60fdc0dd824b127e2b4402a843f1c52001c3c7808b1c2a235c4dd83ff00ae16845168acf001e3bd4751801700aa001c56880270f1e022c4dd843f145a1dbc0058acb15a61754567800f04aa131c00d88cd01ba158400486c50dfe1c4425588130c561e8c3e880a30286257c49d89d7124a0f4444987e30fbe1ce4057807b012619aa00dc4c7022603cc00d4017991a013429e8033119a1b1438b80171cca1b9c7728086806706641fb81bb049624fc1ff80571c52168456987971596175412a84c700661cac34f85f500720714036812d03120a6a019ce290116385429e88d707fe00cc01f84bd1dea3a8c7728e65010d00ce26380950221009e0058acb15a62b3c007800704aa0194013879700860c2426381af03661eec0258842804f01545688a2d0102001c567800b15962b4c00789bb00860c2412a84c70522009c048872b02362334362874302a6018406b82b7038a24ec49b80370575009e0058acb159e003c1848291064201545688a2d000e2b4c0328081011609543cb805d0bfe0334031800b1596013c567800f06120a44190805515a228b43b7808104a6001c569806501163b9470a82550f2e01742ff83ff1b1a3234086821900ae028471489bb019a010c77a84c71d460d9c02484f913ae023408880331272009a024c2250d7221c421b83d50252291449d8a850ea2399402486c5004e19fc0a783b301ae02bc028406380c624ec21b8acf00162b2c56980cd15a201540408255000e003c032879700ba17fc04580631276275c0198ad100aa013c567800b15962b4c007806509f20204129800701163b9470a82550f2e01742ff83ff1b1a3234086821900ae028471480cd00860c2477a84c71d461f6c732897f009216d40ad83f90545018e02184c707a21bbc1e983cb02660fe40f681e50306057a024cd130092092c49f88d71ac231e408c806308820fec041408d88760dc2045c927077203f44eb808d0d06257c3e8894b0d1902060058acf15962b4c0078065000e1ea43d0802707790196196825b0f2e248202ec0430612131c0f5804b00c901460e287828097022c0e283330235009e3d389bb0d8a18ac36987050d59006e56580ad0035001e0058acb04aa2b3c26380551b1a3a8c0278d130832175c0c08ad3001e2b441ff83f50552001c02e8c8d021a0864024824b00ae24fc025804d041210fc71484f100a22b3c0058acb15a2009c12a815c80a3) (q (ReplayFast.packedGroup 5 0x24ec0d489271596358470a82ad054a005c3a0803f11ae22b401583cf0a7a0b9405e805d017e020a008c40d086d0006004800715a61e640018acf0976108404a85bd0ef6000403984b100150006474803704860904127824d10d20e6c2328acb0daa0c7402c80010401002e0058020801300140038acf11820bdc00686d1001623041cd800f0b7a000c04a8a2d15a61e64182800900fa008c16f83e7018a0b3c18780450dfe046c0088067127624dc12b83d1026609d401582e511d21004270873106b21f8c084819e8023103450c400f898e000a003cacf001e2b3c0198007000a2b3412480250b7a000c04a844d098e00f40318009060a00ec036803f0092007c56980110be617fc03e82df145a008408d804f005605540ab803515be159421f878f03721f9c3f287e1026e08d4398401f80222b3c566824902ba36340028cff03322b3c01980071a9603541bf896f127e10fc0298e29001e009477a8ad3159a00442f985ff0b7a000c04a830504923a8c0048e15098e017c22688d7007a3b940998063007e323408d802702aa020c00f402588322b3a00fce65159e14f41ff805c80232b3c566841900b62b4a002cacf00222b341248ad1000a103407e4011959e0014008824915a2103407e4011959e001436e84190b7a2b4407e80110f4a23940f9824308190046565824109f2004200dc7a500ad004603a8ad2800b002c56785bd00060c5404a806500fe000c0058acf0b7a0c544be80050006002c0088acf0b7a009404a84c7008200e413a84190079001600287d500d100160058003159e0c544be8507002216f404a84c70086095c0028033084200dc20280d9072a1e942278049077a046c1e780b7013a15644748adf09422b4c3e385cf00e10016567841904ae000c70a80050fee03c40058acf15a2141c00885bd004a0c5404a84c70086113c01e80490cca0184099803b00521e94474804705f2006c0258003159e131c0058095062a009400885bd089e012401487a5008e0be400d8acf004a000c00580110b7a0254263844f062a012401487a5008e362c4748e2915a2103400f8c790101007e70a800b1a96323408680d5010a25bc49f88d7159e009400180110b7a0254263844f062a01240148ea31dca2b44732801f0e9a01445658d6112260ab432688ad0a7a3bd402e401f9cca38540058d4b191a043406a808512de24fc46b8987159e009400180110b7a0254263844f062a012401488e91d462b4473c813b15a63bd42e9870f003e1cc40168a2d077d019612486d9159a0ef43d286148083002c0018ad10a0e0c54032800d159a0f741de82d304ba0102032c00d0065) (ReplayFast.packedGroup 3 0x3159a00045698285159d000e567800115a613b400285bd00f2004c12186dd000500160008acb00f62b3a001c01b159900065688007000a23940068869159e001c00780090006001400085bd012a1e6402684190015003651686e50dc6176449b8058800b000456780550b7a000c04a8009000e1e645658241001e1dec03f802f002a023a000cacf08322b3c00387990c2a28b40088003159e000402a80950012001400387990ef6185400785bd007a113c036803100323b940358ad300ee25f4006801d05f233fc0cc8c79032606d46a5896f06ea24fc02986df1c523a8c77a84f31cca))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840081000000000a00080000000000800100080a0000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840081000000000a00080000000000800100080a0000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840081000000000a00080000000000800100080a0000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 79, 87, 100, 115, 159, 173, 175, 212, 219, 230, 235, 250] 0x4000840081000000000a00080000000000800100080a0000020000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j6.mp hpred)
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
    exact (j7.mp hpred)

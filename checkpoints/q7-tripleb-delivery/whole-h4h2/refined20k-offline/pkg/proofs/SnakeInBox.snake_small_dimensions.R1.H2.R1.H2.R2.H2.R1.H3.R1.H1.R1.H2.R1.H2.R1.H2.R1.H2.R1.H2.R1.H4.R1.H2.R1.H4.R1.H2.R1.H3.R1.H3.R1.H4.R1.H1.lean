import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1518f2)) (leaf 0x17a2e45a835)) (.fork (leaf 0xc21642a849) (leaf 0x20238440861))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23646a859)) (.fork (leaf 0x14224447889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc35867) (leaf 0x124898))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ca19431825) (leaf 0xb8569236))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13a26c4681d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5702e)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2b5)) (leaf 0x1822e45b839)) (.fork (leaf 0xc217c2d81f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x16e27c4c897) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1be3446788f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762bc568ab) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x11e23445883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822c457891) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x181efc2a8)) (leaf 0x16e2cc4b837)) (.fork (leaf 0xc21742d81d) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1a626c49883) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da3346288d)) (.fork (leaf 0x1021c437831) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1ce19c31847) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e634c49853)) (.fork (leaf 0x2022043f879) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x15222414809)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1762cc5583b)) (.fork (leaf 0xce19431823) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b22844c889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xea1942a835) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1ac3282d) (leaf 0x122894))) (.fork (.fork (leaf 0xca15422843) (leaf 0x114a27)) (.fork (leaf 0x1c22844e899) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19a2b44888d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea1cc1a833)) (.fork (leaf 0x1762d4598a3) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17aeee2a4)) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a22c448889) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d633c6588b)) (.fork (leaf 0xde19c2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1131a5) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1822fc5789f)) (.fork (leaf 0xda19422825) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17a2844e81d) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1ae35469893)) (.fork (leaf 0x104a07) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2c4578a7) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x17a2ec598ab)) (.fork (leaf 0x10aa13) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d239c638a7)) (.fork (leaf 0x13225c4a889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1de33c6584f)) (.fork (leaf 0xea1cc32835) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1d62b45588b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0x121812))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1de3ac678af)) (.fork (leaf 0x1822844f89d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1b235c63857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c456831) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 57 7 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1887092ac)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ba1742d81d) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e61cc31853) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1622a452889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x18e31461883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1be2844f897) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1aa34c4a855)) (.fork (leaf 0x18624c41803) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xea1541a815)) (.fork (leaf 0x1622bc568a9) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xd619c31823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1762744d88b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1dc39857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023fc778df)) (.fork (leaf 0x1622b45288d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1b232463889)) (.fork (leaf 0xda1942682d) (leaf 0x123896))) (.fork (.fork (leaf 0x109145) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15629c51883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23646b899)) (.fork (leaf 0x19e27c4888f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xba16c2684b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 61 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1776e75cc)) (leaf 0x1ea2d44a835)) (.fork (leaf 0xba16c2581b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1c23746689d)) (.fork (leaf 0x16224446889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x19e3346584b)) (.fork (leaf 0xfe1bc3582f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1141bd)) (.fork (leaf 0x1ca1a432845) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de3ac6586b)) (.fork (leaf 0x17a2844e895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e234466891)) (.fork (leaf 0x1021e434839) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2102202402803004)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2bd)) (leaf 0x1722dc4c839)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d439865) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de3ac738af)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19623c45883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x7a0d416825)) (.fork (leaf 0x1e22c457831) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 56 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(bitC h 29 1 3 (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1857032aa)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023846f8a1)) (.fork (leaf 0x16a2644a893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1e61dc3a873) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15229c52889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023045e8b1)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba35469895)) (.fork (leaf 0x12622c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xda1341680d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f62ec5583b)) (.fork (leaf 0xe619431843) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1d239c72869)) (.fork (leaf 0x13e2744d88b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21dc39837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622b45582d) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ce35c678c7)) (.fork (leaf 0xe21b43282d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227448821) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2b44680d) (leaf 0x105603262))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xba15426845)) (.fork (leaf 0x1e62d459893) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x17e6f52a6)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c237c6789f)) (.fork (leaf 0x1a625449883) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1da344668c5)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17a2744a81d) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e635469853)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x14620c11803)) (.fork (leaf 0x17e2bc5582f) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f62f45d83b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1422644a889) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21d432835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ae324638c3)) (.fork (leaf 0xe21b43584d) (leaf 0xce595242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c22844f899) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ae34c63857)) (.fork (leaf 0x13a2344580d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x18bf102ae)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1be344678c7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d22c454889) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1a631c61883)) (.fork (leaf 0xd219c32829) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1da394668ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba35462855)) (.fork (leaf 0x19224444809) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622bc56831) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe61ac31823) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de3b47586b)) (.fork (leaf 0x1422744d895) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1a233c64851)) (.fork (leaf 0xee1cc2b837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x85)) (.fork (leaf 0x17a2b45282d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3584f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f63dc79873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1c23646a859)) (.fork (leaf 0x19e2bc4788b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62ec59893) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x176ee65ca)) (leaf 0x1722d44a835)) (.fork (leaf 0xf21642a819) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1a224447889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d633c668cb)) (.fork (leaf 0xde1ac3382f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f63cc59873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17a2b44e83d)) (.fork (leaf 0xda1a432825) (leaf 0xb956b236))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63bc758ab)) (.fork (leaf 0x17a2744d81d) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1a233464851)) (.fork (leaf 0x1021e43b875) (leaf 0xf15db256))) (.fork (.fork (leaf 0xe615429843) (leaf 0x6d05a)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2b9)) (leaf 0x1722dc54839)) (.fork (leaf 0xfe17c2d857) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3446788f)) (.fork (leaf 0xf21d439855) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d61b43584b) (leaf 0x120890))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15623445883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1422741081d)) (.fork (leaf 0x1e22c457891) (leaf 0x1646c1298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 56 6 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 44 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1558fa)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742d855) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x2023846f8d9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3746684d)) (.fork (leaf 0x1021c436831) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x2023045f8bd)) (.fork (leaf 0xee1bc33827) (leaf 0x11e88c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b2354698c5)) (.fork (leaf 0x2022043f841) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f62ec5983b)) (.fork (leaf 0xd619431843) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf21dc39867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844e891) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15a2744680d) (leaf 0x131832))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1538f6)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ba3344e85d)) (.fork (leaf 0x12e25449883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x19a32c6288d)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1ca1d432845) (leaf 0x11d80a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13a2544681d) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e6354698c3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11620c05803)) (.fork (leaf 0x1de2fc588af) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1021842f859) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1722644b889) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1ea1d439835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ca33462845)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xcd593242))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4e821) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235c4b857)) (.fork (leaf 0x15a2744688b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b448831) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x15787e)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1d2394628a5)) (.fork (leaf 0x1aa2744c895) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1a233c6588f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1d22a452889) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1a631461883)) (.fork (leaf 0xf21a433865) (leaf 0x11f88e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba3646a895)) (.fork (leaf 0x13224444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622bc56891) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17a2ec5689d)) (.fork (leaf 0xe619c31823) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23a472869)) (.fork (leaf 0x17627c4d88b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c2344678c9)) (.fork (leaf 0xee1cc33857) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023fc60881)) (.fork (leaf 0x1da2f4588ad) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b42682d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1662ac51883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc59833) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1528f4)) (leaf 0x1722dc598a7)) (.fork (leaf 0xb614c2581b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ba3546689d)) (.fork (leaf 0x16228448889) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12581a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ca2b452825) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1822fc5d89f)) (.fork (leaf 0xea1b432825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1422744681d) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ae354698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2402803004003004)) (.fork (leaf 0x1622bc558a7) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x63e)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1be17c2d84f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1de3a473867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1be33c6584f)) (.fork (leaf 0xfa1d439835) (leaf 0x1288a0))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762b45588b) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ca334648c5)) (.fork (leaf 0xd618c2582b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14227c4e899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1be3646b857)) (.fork (leaf 0x19626c45883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x15a29416825)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(finish h)⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x15687c)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2023846c8a1)) (.fork (leaf 0x16a2744a893) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xee1cc31833) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722a453889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4d897) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1aa34c62895)) (.fork (leaf 0x18622c41803) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x7a0d40e815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xe61ac33863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2744d81b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21dc2b837) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x17a2b45582d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19231c62889)) (.fork (leaf 0xfa1b43284d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f63d4798b3)) (.fork (leaf 0x15629451883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2444788b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc59893) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1548f8)) (leaf 0x16e2cc53897)) (.fork (leaf 0xc21742d855) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a625c49883) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba3446684d)) (.fork (leaf 0x10c16f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e635c69893)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12222408809)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15ceb2294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe619c32863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1b22644a889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d432855) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ae33c648c7)) (.fork (leaf 0xfa1b435865) (leaf 0xcf597242))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844f891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15a2744888d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2d459893) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x18ff1862e)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xc217c2d857) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2644b893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1a233c6384f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21a433849) (leaf 0xc758730c))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19226444809) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1822f45689d)) (.fork (leaf 0x1ca1d432863) (leaf 0x11b806))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63b4758ab)) (.fork (leaf 0x17a2744d895) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e234467891)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12b826))) (.fork (.fork (leaf 0xb615429843) (leaf 0x87)) (.fork (leaf 0x1da2b44682d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc3382f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b235464859)) (.fork (leaf 0x19e27c4780f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xbe16c2b853)) (.fork (leaf 0x17a2d4598a5) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x176ee62a2)) (leaf 0x1722d452835)) (.fork (leaf 0xf21642a849) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1b23544c859)) (.fork (leaf 0x16224447889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x19e334658c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa2f45689d)) (.fork (leaf 0xea1b434865) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e2344668c9)) (.fork (leaf 0x106a0b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x6a054)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x155ea4290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2b7)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ae27c4c897) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be3446784f)) (.fork (leaf 0xf21d439865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15e2b45588b) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ca324628c3)) (.fork (leaf 0x1d61b435863) (leaf 0x120810))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13623445883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822c457831) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 56 6 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15587a)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1a62cc49883) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c436851) (leaf 0x12681c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ce19c31827) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x2022043f861) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1f62ec5989b)) (.fork (leaf 0xe61ac32863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ea1d432835) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622b4558a5) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023c4748b1)) (.fork (leaf 0x1422744c821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762d459893) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x153876)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fa3746689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba334658c5)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1ca1b432845) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ae35469853)) (.fork (leaf 0x1021f43685d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2c4578a7) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1f62f45d8b3)) (.fork (leaf 0x1021842f85d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c63867)) (.fork (leaf 0x1422644b889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x19e32c4784f)) (.fork (leaf 0xea1cc2a835) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1762bc558a3) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61ac2582b) (leaf 0x121892))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1c22844f89d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3646b857)) (.fork (leaf 0x13a2444688b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c456891) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x188f0a2ac)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xfa1742a84d) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x16a2744c895) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e61cc31833) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x10114b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1722a452889) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x19631461883)) (.fork (leaf 0xe21a433865) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be2844f88f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x18628c41803) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822c4578ad) (leaf 0x160eba572)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe619c31843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17627c4d893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1dc39837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622b45282d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d232463889)) (.fork (leaf 0xfa1b42682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16629c51883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b235c4c859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x107607262))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62dc59893) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x152874)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xbe16c2581b) (leaf 0x1d239434865))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a224446889) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1d6334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xea1b432845) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17a2844e88d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1a233448851)) (.fork (leaf 0x1021e42c839) (leaf 0x12c828))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2bf)) (leaf 0x1f22e45b839)) (.fork (leaf 0xbe16c2781f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1d439855) (leaf 0x128820))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1d62b4558a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d61bc3582b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b235c69857)) (.fork (leaf 0x15626c45883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 57 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x185703604)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xba16c2681d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023846c8d1)) (.fork (leaf 0x1aa2644a893) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1e61d439863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1622a453889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ba35469855)) (.fork (leaf 0x14622c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xde13c1780f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xe619431823) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17627c4e89b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21dc33857) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc7d8df)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ce33c63847)) (.fork (leaf 0xe21b42682d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1f63d4798d3)) (.fork (leaf 0x14e29451883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b235c6a859)) (.fork (leaf 0x13e2444788b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xea1942a845)) (.fork (leaf 0x1762dc598a3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x154878)) (leaf 0x17e2dc598a7)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16625c49883) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ba3446688d)) (.fork (leaf 0x108a0f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce1a433863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x17a2744681d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021fc3783f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x18620c21803)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xd619c32863) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x104139) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1722644a889) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21d42a835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ce324638c3)) (.fork (leaf 0xe21b43582d) (leaf 0xced96242))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844f891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1be35c63857)) (.fork (leaf 0x19a2b44688b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x18c7112ae)) (leaf 0x1722dc5a839)) (.fork (leaf 0x10615d) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea39462865)) (.fork (leaf 0x1aa2744a815) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233c6388f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d22e454889) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a632c61883)) (.fork (leaf 0x1d21a433865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x10813f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17e27c4d88f) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1aa3144a855)) (.fork (leaf 0x15226444809) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xba16c0e81b)) (.fork (leaf 0x1822c4578a9) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ca1b432863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1ba2844e89b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1c234467891)) (.fork (leaf 0xfe1dc33857) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7)) (.fork (leaf 0x1da2f45682d) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3582f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x16a2a4528a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xea1cc2a853)) (.fork (leaf 0x1722d459835) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1776e72a2)) (leaf 0x17a2d452835)) (.fork (leaf 0xbe1742d81b) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1c23746a89d)) (.fork (leaf 0x14224446889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x19e3346588b)) (.fork (leaf 0xfe1bc3584f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e634c59873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3783f0600bd1742d05603c)) (.fork (leaf 0x1ca1b434865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c234466891)) (.fork (leaf 0x1021e43b859) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe615429813) (leaf 0x79072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2bb)) (leaf 0x1f22e45b899)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16e27c4b893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c4784f)) (.fork (leaf 0xf21d439835) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15e2b45582b) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d61bc35863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15623c45883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc48831) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 56 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 45 [46, 47, 13] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x184f022aa)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba16c2a81d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023846f8d1)) (.fork (leaf 0x13a2644a893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235469855)) (.fork (leaf 0x20220438861) (leaf 0x12e82c))) (.fork (.fork (leaf 0xba15422815) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xd619431823) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e2744d893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21dc39857) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1622b45588d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1c22844e891) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2744680d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x20230440841)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 60 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x17def42a6)) (leaf 0x1722dc53897)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba344668c5)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1ca19422825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ba2f44e895) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e635469893)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12620c09803)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1021842e859) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22644b889) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21d432855) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762bc5588b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x19e324638c3)) (.fork (leaf 0xe21b435865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de39c678af)) (.fork (leaf 0x1822844f899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be35c69857)) (.fork (leaf 0x19a2744688b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c456831) (leaf 0x1686c9590)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1578fe)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ba1742a81d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d239462865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1a233c6584f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12781e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722c454889) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x19631c61883)) (.fork (leaf 0xd219c32849) (leaf 0xc658523e))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17e27c4d897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1b235462895)) (.fork (leaf 0x15224444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee15c1b817)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe61ac31843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239464869)) (.fork (leaf 0x17627c4d81b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e2344678c9)) (.fork (leaf 0xee1cc33837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xae15429843) (leaf 0x5)) (.fork (leaf 0x17a2c45682d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b232462889)) (.fork (leaf 0xe21bc35867) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63dc798b3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1c23646a899)) (.fork (leaf 0x19e27c4788b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb215c2a853)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a6ed2a4)) (leaf 0x1722dc59897)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ba3546685d)) (.fork (leaf 0x1a228448889) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d633c658c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12589a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1ca1d436865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x102a03) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x640a813024043084)) (.fork (leaf 0x1622bc5582f) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1822e45a899)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16e27c4b817) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de33c6588f)) (.fork (leaf 0xea1cc32855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61ac3184b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fe3bc758af)) (.fork (leaf 0x14227c4e891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1962ac45883) (leaf 0x130830))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xea1941a825)) (.fork (leaf 0x1822c456891) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 57 6 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1568fc)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1742d81d) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744a893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61dc39863) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d22a453889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ce19c23827) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227c4b88f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1aa34c62855)) (.fork (leaf 0x14624c41803) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1822f45d89d)) (.fork (leaf 0xd619c31843) (leaf 0x11a804))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1762744d893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1dc39867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17a2c4568a5) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43282d) (leaf 0x123816))) (.fork (.fork (leaf 0x105145) (leaf 0x1f63d479873)) (.fork (leaf 0x16629451883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1b235c64859)) (.fork (leaf 0x15e27c4888f) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xee19c2b847)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1816fb2a8)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xc21742d84d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x16626c49883) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ba3346284d)) (.fork (leaf 0x1021c43786d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e635c69853)) (.fork (leaf 0x2022043f87d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1322240c809)) (.fork (leaf 0x15e29c4782f) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xce19431843) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722844c889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1d42a835) (leaf 0x129822))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xda1ac3284d) (leaf 0x122814))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de33c5786f)) (.fork (leaf 0x1822844e899) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ae31c4b857)) (.fork (leaf 0x19a2744888d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2b3)) (leaf 0x1822e45b899)) (.fork (leaf 0xc217c2d84f) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae2644b893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de37c688cf)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15e2b4558a3) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19a324628c3)) (.fork (leaf 0xf21a433849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1e23bc758af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1922a444809) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc54831) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca19431845) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63b47586b)) (.fork (leaf 0x17a2744d88d) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1a233c48851)) (.fork (leaf 0xee19c2b837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5602c)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d236464889)) (.fork (leaf 0xe21bc2782f) (leaf 0x124818))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23646a899)) (.fork (leaf 0x12223c46889) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xee1cc2b853)) (.fork (leaf 0x16a2cc52895) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3f0a1c3c93b129224aa1c2c92918ae249a1b8c9f117250da680d816920390d9e3928a5481830304061877e86cb2cfc1b1c72510490d164ce834486c31a0c34786c486bf2d7c5b9435d8d7e30ac360435b96762e4a1abc7f30fe2047a1aac8750cd61a821a9cb85142a0d465fe8410869f07ac1394349817a1e021a2c99b023d06860d08b80867f20bc6238826867b221419dc1df04e90ce63d18c370f490cde2078b84866b25b44b78b9286672cfc56b88250fe61fc408f88e514a90cc63508c2b0d3d0cae2098b8486432214171431b96fe1e0461b877e862f2e1450a8b8306fe104218ac0f102450c464af8c5712b90c3e06f811e861b2cfc412430b8fde2e1a184c1690b1909f6156827c860f2dfc43a874f16fe178c557878085ff2e040968505032d0bde5a0882485e71c8c08f42ef8512077c13c42ed97021c843d142eb82661bfc3a586f685c7074c13e42d987da0fa409042d195ae2b640cdc19b17010b3e4b08c5312c90b364b8896b02450b2e2f0897112590b2622e8540858f15e429a42c587260e4408942c387020df408942c1970a0c7411742bf870e0e1408942bda07a413210ac2151d010aee10a8e7e8573085473e42b7842a39ea15ac2151cf105ce0b98d96852305cc6ca428d82e6364a138c1731b2109be0b98d8e832b06546c4426d832a361a135c1951b09099e0ca8d8284cb06546c041cf839e35aa131c1cf1ad109860e78d6684bf073c6b2425b839e358a12cc16f1ab508261048d088493082468342438412341211fc2091a0507360e68ce683ab075466b423d83aa33520fdc1fb1991084e0fd8cc6832732e41098193195508de1098ca6846b2ddc176411996ee0462119cb3d046323a452a422f88461042116c38d022508a64668a65148508964668a651201088e74988eb1d29085673a81351ced065e0cb8b8083fb2dfc3c38c150f09074666f8ce1010f021c5c141cf9abe04cc6b041959afa1c9c6bf418f9ada2f346b741859b32366c0aac15502c22dfc3a38b8082e7362c09e8d8c82e335346a58bc51a4505be686816f040e08246a3817119f2342468d816f041207346a381711a9234bc6988d231a2e341c10a8cf682e334dc6778bb519e105be11181850412342c1038cfd03fa33b40ea8cdd03a205cc0c78195039e05c40b7904b209231b20b7c16f18f505c60b88c88839f073c6494195832a32820c7c18f196105ce0b98cc083a3074466741858412081c0e681d503f6347c6908d0f1a1233e467d8cf119d2335c6648225032606146548cab194a32640448c96844b32e435a8cb48447082410381cd1a6634d46918d0d1a36342467d821599ce337c5d78ce08427084c64a812f192d084e0c28c98841333fc09d8d00840f07340fe8cea839b081c10481cd0326061465d8cbd196a32a46558ca51932020464b420983f6332a103c1d519b107f60fe81fb03a233320fec1d519b507ee661813719890756668813119a507460b981cd197d05ce0c78173195d063e0ca818f193d06560e781951921073e0e781d12092411c63541d182de31e20e7c171190d07360b98193195905ce0c781731939063e0ca818f191d06560ca81cd208e411463441cd82de31da0cac1711909064e0b98185193505ce0c781731919063e0c78193208a410c633419382de31d20c7c171190506160b98c8b030a063c820903f18c5063e0b78c70830b05c463f417382e60614821904118c906160b78c7282e732040b8cb7b18f905be5bb8c6e82db0024609800a82d70024608800a82d30024607800a82cf0024606800a82af0024600800a828700245f3800a827f00145d18006827b00145d08006827700145cf8006826f00145ce8006826b00045cd8002826700045cc8002826300045cb8002825f00045ca800282472df45bc8b8e82432dec5bb8b8c823f2de45be8b8a82272ddc5bd8b888207002c5ba800882032d5400540fb95c6002a07cc8ff000d03de47e800681eb23ec00340f391f2001a078c8f7000d03be47a800681db23cc00340e391de001a070c8ed000d037e45d800281b722d400140d99162000a06bc8ab0015034e39d800681a31ce400340cf8e6e001a066c735000d032e399800681931cc400340c78e5e001a062c72d000d030e395800681831ca400340bf8de2000a05ec6eb000502ee33180068173197c00340b78cba001a05ac65b000d02ce32c80068163195400340af8ca6001a056c651000d02ae30c80028153185400140a78c22001a052c60d000d028e303800681431814003409f8c06001a04ec601000d026e2ff80068133172c001408d8b8e000a045c5c5000502262e18002810317040014073800e16fc0024071800e16f4002406f800e16ec002406d800e16e4002406b800e16dc0024069800e16d40024067800616cc0004065800616c40004063800616bc0004061800616b4000405f800616ac0004059800616a400040578b160022029c30b000901461648000809f04f4002404d82760012025c0f7000100c60538004805f028c002402d81420012015c09f000900a60348004804f00ac000402580520002011c0250001007e0028023000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x9640b8820902df34bc6a2816f1ab9160e0c28da48b0336e46db8581031f369c0c78da88b0307ec2becd7704da0a442b9c1851b4507ee13185730ada35140fd82091a6115ce6ac856d0adf34fc69b8d571a9a2f1c6a5456d83f634b42b4cd0d0ac7075468941fb83aa147c68c41d5848615542b1819383aa07ec2a581928ac7074467245558a3233d22a5ccb30bfa32d22a4ce67028639a22a2cea1027e3a8a29dceaf12123ac2297cf7114463dca294cfe115623f8a292d00d080a402a291d02d02d640ba290d03502da40da104c51f040f34741048519040e33e228fc2490a3a07440e6451d8a3233da28dce1f04ae388228cccef0c9e33c228bc07d00e914565c1837705ba0eea289cb8716461f7c58745118bba1e22287c40515d214fa286c837106a0b3227fc135063213fa283c97d1725140e4ae89670be213a40918977172513a64ba84e889ff0b7c16b44f59536316c54b44ed8c66202a274c97b0245130e5558a98897703dc0778a40896f19a42ea85d0896b199c334811e89672414258caa9153112b632086c1017220aa255cb8115a20bb425588e5094912ae1e4895c894b0bb408f44a183962e42116c3890459125654b8c3d1539124629d8b8689071e0c5bf4405964a15545c343fb8d860e741f2c6cf02450f565d8821e8797091408782208793243c488811e874b12dc25c8120874311e423b8112873b1b0c05786be870f153c231854086b73f045348fc286ab1e8c5c043538fa21f5c5c9433f8ac20eca190c84717250c565358a6d17250c36485892881b337546f540279c3e092c7104023804e008c01c403b8e3a0c3201cc413170500de320882a806b1c8c2504025983a1b22011c025006a00dc0118027007200ec06c41a191d22b5c18840eb88ba101a06ccb7f170e2abc1ce8087170e0c5c1c28b8517fa0e8c1f28b8307860e840ef853a804700dc5bf80390076009c097802301d62abc0d08aaf113a288c2fd8b850886111c5fe83ab073e191c1c2811f01b22b4418842b1913a191c3f9836483432dfc3d8873f0df21e12075c023006e2dfc01c803b004e22745c2844717fa0eac1cf8641155e0f2a070cb3306b5008e01b8b7f155e03ac0148037004a008c01a803b170200e4013812f0642122c07082b114462e145fe839f087a11145c08b7f062a21f4442888304ea09dc0f082a3094a06841cf83c883431244393819d09fa06840b48b8309062e4218aca23170a2ff41cf838501820d4c19f83fb167e20b41ab80d9158e0c42070c02506422e0407082b185621002070c0eb005200dc0128023006a00ec09780390642288c0138b85088e11145fe839f16fe038443e8885110609d40f083c907961b3432086c110560f54423849481c303845118b85088e2ff41cf833106aa0f2a070cb3f026e2e145fe839f06620e1418a80ad0152048c0708405117e0e9218aca23170a2ff41cf844706ba0e1c1ea8314892320b44218495120a2b3424841a18a260d7c0d044a5967e1c7441680d3094106862828513120a24ac54e8b590669066e5c081a117a6066a250cb3f093f295c6298a5a892b24141af8491866a24aa1e4cb3316760eb619a83c8874b0bcc52b4355815a02d45c0833f0e4e067428283a486a70eb45bf4349817e0d22190c035007600dc01c802707822dfc1a98895144619ac5c2844717fa0c841aa448b88862e12240cb7f01820eb4416447f8e021bda1fdc6af0d6a1a8a190c0ad01661b12168cff502ce3fda075c025006e2dfc23f82d1007200ec013832116fe03ac5bf8aaf16fe288c5c285fb113219ac1fd874101922ff41aac39f079503ae5578b7f06361c1c5c28bfd073e03ac1e54321806e2dfc0128355064200d4245447f90ea0c8644283af064103ae05683f301d610021fdc0ad01661b2a1d7cbe304e90d5601b8b7f006a00ec0138353970a2ff41aa42d1806e00e401a802900760094013802308fe2e042468b81026e0a9c5bf848103420b44393835307f602cc5578385075e0f04091448d854e100223fc025006a00dc5bf8b8108fe122e01d802706620d4a1a7c2a7069d121679b83ef1e71120e21283a289032e0409682a7034111fe43a82a706410cf643a833c88272e142098bf9081d0cce392833288fb3c2478f447b8e8a11c65688457920a2a6222acf7f02ae3e02227cad1153d102e80b840a88772e141c5840e887311b429a443788c614da219c3a701822962208c375170510364cf833686d30da4810440b86d2407a1cac395170510265318a611725101e2a7853e880b03cc07b8926880309dc5ef827287f721d433586a281c30384071892687e722741d543c196fe21d41e043e59706154c46a83b487bf2cfc38e8a54874b2abc482892b1702189c1d2811f0e962a64569894503360ac41ae43d5929e25144954315826e006c18a83d50c4e0b34112812287ab2cfc52a8723074a047a1e5c2cd0793241449543c18e9e03221dfcb61166e226c5b940c996fe1e0c0648780874f0e9c5bf43af91be03cc52c4315816e0c521d6c0cf01961dfa18ac315024503060608b7e8757288c2fd835c8753199c31243a781a203343bf43a5918e0e121d1c41117090d561aa839f970a2854208439d862e0d5419e83308737154c0ec853a862b0c5407a8926872f154c29d4395876e2fac1dc4315816e0c521c8cfc10976) (ReplayFast.packedGroup 6 0x16d476b42b984461ab415ac2b9056a3a2a111c2231d851ab63ca826b84d61ab472847958f221a7634e8e3a8f231e1434dc69b1c4d1e163c186998d3238423c1c7830d231a446fe47838f021a3e3478dec8f0314a4137c26f1bad14a6228826584ca370a228c523030b06146d743a9933a18b409887e90c920ea2178c45105e107560ea872a8a4b075411bcd3b046e14a46a9452383aa096e12d85231a790b4616885248df71bec292470d85a21c323bfc6fb0e191df67de8fd08ef73efc7e747799f7a3f3a3bbcf991f591dd67cc8faa8ee73d74340476f9e663d2a3b6cf351e911d967998f488ea33c2479047479dc23bda39ecee31ded1cee7718ef88e73152c76642159c8a085239bce4704291cd670e8e308e67386c71847319c3a38ca397cdf31c0d08261048de28e5b08246f0472b9a76096a0eac72903aa3452394cd111a510af681282bc8e2f408c15e4713a04a40a2388d023205107ee0fd8dca8ac707ec6e4420983f608246e6426784ce36c20fdc7110ae60a44136856303f635e2388c2671b691c3e1338db2857b409c15e4369a0320da2292d0090a491c3680385248b8740142e14705a006170a168cfdf05a11bee7ee82d08d173f6c34546f79fb21a2a344cfd70d111bd67ea86888d071bcc7c746819ede1a0a297cf6d0d0111567b584550a5e3de222ac4551f0d1bce37886f31eca14bc7ba46f388aa3e0a378cf4f0dd73cec374cf250dc73c4435bceff0d673ba433eced30b6b088c75f454b9d2219f22a2ce8f0a950aee74682ba8a773a2415c4223856a14ec2a28e8704463a5a2a2c5451d4914ee29d8eb2842b395c10a42b79caa0ada138ce5304e11526727826a856b1ab415a85491c9a16d472e45498a9239aa356ce370d3b388c34dce0d0d3337e4348cde90d1f374c137cdbf04cb06146d5425b9aa208da0c2c529030a09bc1328d711a9e096a0c2c1851b3914a669c85239a2234920e8cca503a1148665181d0857b0af4290852320651486290903a857b0af42948523206114a6290903885a30b447f985291fd10b461688ffc8d171a2c7f885291fcd1a2e1688ffa8d131a247f785291fc91a261688ff88d071a0c2978f7c8d0711547c546818d0214bc7bd468188aa3e2233fc67f0a5e3dda33fc4551f0919f633e867f04463a7a33fc5451d5919f629d8eba8a97152c33e82231d3919f62a28eaa8a9714ec75c42bb8576152c1118e9a8a97151475442bb8a763ada15cc2b90576088c74c42bb8a8a3a9a15cc53b1d69085610a82b90b6a399215cc5491ce50ade15d82b70b6a398a15bc5491ce109c615c82710b6a3982138c5491cdd09ae15b826b0b6a397a135c5491cd9099e11e828d0ac6097e6ba826a847b06146d04237846e09c4133825f1ae508de0c28d9e83a308fc28c81d1042708f410982370a9519e638187e70c19141e4198837107220d428188df024617c44b084e90a0d12de2cb83c9023e17dc25b467782a6164a0b5c16b16b22da2288c13100f201d220acb85084616a21eaca23082903fe0998461021203fa1e5cb7f0f6a1442049c131012601d2122c245021e0f541e54407970e0de4203466d825e12da23fc13308fd1996098809700e9198e0998159025203fa32fca230875197609883a8877f05b41df465b954a2aec54c42e385120b8a112c13f0449145e098809506f6077428b465987c62ecc1ee459584ea2f6413c44e3885205ac2718594897304f425c8125034604440a0465596fe05e45e4817a8ca7228c0b68add14422dca1a4c34916fd14f629e8b868ca314d45c346378a7e2e1a318c7ab17010ece1d98b828c5704d445e462982ce2b92312c16916ad188e0b58594883310645c24417882e2e1230fc4151709186e09d86648c2704dc3094619826603fa1d8c3b117050ed61da8b82876f0edc5c143bb87762e0a1dcc3b91705185609e873c8c2304c403a4033825e00ca0cec19d1701149e0b38526833306645c0417f82fe2dfa307c17916fd05f60be8b7e8c1b04cc37b46078f0a2dfa302c77f16fd180e3c08b7e8c0305ac5b445ff961a2e1a2f6cb0f170d17ae0b68b728bcb2c245c345d996222e1a2e9cb0b170d14de29b8b86897f04c431244bd897a12fc5c8456384c2158c2b6cd550ad3352c36a8d4c8ac715b42b4856d1a1a158c6948d11047e14640e885d1847a084c2a5823719462e9c65245699a46349c2b445cb83a60aa413f45c982ee2dfa2e3cdcf0f7237421dec37505b20ef22e2c12f120e17e42e8454b8a9632da292c5252021170e292900e8adb15b46a041d183a2338a28cc51919e517063d28b808b7f07742dd45bd9fd62b2c7f6436b9dca0dac77345bb82620e0428b45b99c3e20ec71045b79c3e210471045b59cb6228472c45b39c5a387c5f28e208b633b944b98ee68b5f2aac27a45ad97060dd421183ba87070e0c20a419f833e2e022d5cb1f16322e4a2d4c3750829169e20a8bf1081d10fe5c2841d087e10622d2c153050e09ea2ccc64d05ed165e3a58751023d164e14782748b2307cc0f88112889b112c226858f8c9a1afa2c6cb810e4a0d522c5c15304e916263af8761023d161e09785d08b031d6c3aa811e822f045c3868b7e8a3f2414554893087d71c7441a882887cf0fac1f38b90841316042c18173032a07ec6bd81cf0412343428f85859a2e09640b88d2a8413))) (q (q (ReplayFast.packedGroup 6 0x15164a885448e73254439c45638a42158a133c52104cd11460e8852108a107ee29081fa8d5b14844a881d10d591f2e0e8852112a21f2a3dbc52103a21eda3c2c52103a21e123cbc1d10a4225443cb8f008de3074429086f08f2b14840e88794969f074429087911c711e0629081d10f0114a629081d10a51148e29081d10a45075629081d103a91e0e29081d10f0638525a6c2090e5d1dfe2de877e85a316f4168470d8b7a1c32345c5bd0d151bde2de86f68eef3e343bb4b399f1a1dd2596ca6d0a5d1a065368f5f0d012c967c68f94963b3e347cb4b198cde19c408f46019426180257dc87315cd00a62e4802902f92bde0ac815d02252bce334875b10a92bb60b1816502250f2e5bf83cb0bba1ed45724ae98246206446f8a5895cf22643ac886c95cb30b42414ae38bf62b5c4ae4ae19c3e09547104adf96ca165256ec319063e044a56ccb83010a15841d84ad3970e1fbc5a085e48b532e1421385a8959f2cfc392882c95972e0c21383948b4f169c5c249b597063c3c24289b49587206424f4ac19032291255fc15f054e09ea55ec87f0c052ad60e885210a5203643c08aa58b8e36f20cfc12d033d26ee2b089ba94d70da4382840b14d5149644a87ed0a4929ee2c48a9494ef240c483811e922b2abc48a4a7585121652539cb85063a10ac1a8c351065529a6221837507b11cb65548a9c841314843968a731b7629bc534820894e7158c1044a6f9342369a290cd6d022e35ba0e8c1d10bce1482536cf63142a3d82535d02b057929a613381fa94af171c6d44a53970e15d4075411183460442528cb3f162522fe45f88db0c55276e4ed8a5a949f109c20d4a4b8e1228f64638a3e946b0c1422183e285d7047c39182ea813f027c05286c0923324645c24a318d8a027435f4a2d970e2d042ff48b18d9e177c4588a2b98421a8a46bc64111ad289e36886d31725289609185f107f5015636686410d89008e01180550065286e2218a23059a25244204a118a0a135232ec6470cb9280643f85e3066125062218ad1128127e64748a5e93e7057c4f8c2ad08010c6e5bf8ab90e160c6a25dc5f10bee048c08f8703097505ae556816a93df24ac077892893cf17c44ef49e3807e00ca4efc64d06b90ce619c8b8093bb239408f49db81da29522a1c5670a8615024ebcb85064e275622183368ad715ac1844917859a245c09149d3859a048c466893093a32cfc49c49cf854e24824e6c7b102450e467e58fcd07223ebc7da49c9863e0c640f349bb810a26224dccdcf037237424dbce1f108a38824dacf1713633cac7a049af859a143401b45258c8e20920eac1d502e214924d6c31f063225ea4d4cec51db126966e787cd1ba126866e781ab1ba1267e7d18fb493271c4438b494b97021634392894a931737dc6ff4989822a08624c3c5510a811be62cb86f8930b387c4248e20818b20ac062882493070ca4191811283cf079c0f4811292f7076c0ee811292eb2584628896292cb17c44b0495f851e051413b4959955e11ea4aacdcf0f7e37424a8ce8311aa3a1237cc6f90c1925365a0864d0b320314415494b813e18c24a4ca23128717c41674925906624924a0ca23127f17ec4b04939906a220a49bc60d023d249641c8b9292473cbc7a2492182be09ca051c0a301361b0248fc2cd024623744b34919884e0e8a48bc8cd125924562cb8a9691ff2ae416548fd9f723f2a47dc15f170123e64748ac712cd23de3bf86f706d21c14388840b0e2d238e471882291eb20dc09148f3906e186a478c2af172123be19483230b2123b65c2861f17e60e8a46ccdff1c2506862fd81a091af20dc41548d3859a048c466851e918720dc322882a917b18b425f48bb970a109c30f48b784e62f5c13c48b581a6031c41648b18bbe1b3c35348ab95522242454cb8703be229e2a98536914b178c55c892889f313e426a48a38e8a1d742c98b7e912f1c943268b491049224640c883c911307bc0f68802910f20b441587190c820b32441c71d105921de56685ea90bb2dfc3078bcb02fd210e5c182e707d20eea400c2cd108620021cdcb870af20e6a42dcb8115ae163242ac5d70b0d2146153827e8e931d343a4811e909f176c2c3484d8e9211fa420c123059a237c4b3483d948e2914466883b8e12048a079ca4501e628fa411c8c70c552086438881f8e9e21b240ec641106e06ce4178c35105506b60d681b305b1206e14481d304fd20665328a670245205e5bf81a7008a195240acbb10771204e3a78aab153d03ae0758b86822304440be439b87362e1a408c1a3034e0b62406c47508e6044a404c1a3034e0482403c085076520162a785408b5f1d3c2d74803865a0cbc0894801866a20f416647ff91c618aa3fecf451e8e12147958f0d1e2d1a267e286888ff73e7c7db47f59f3e3ec233fcf911ece19fa3f4cf3d1ea11f9e7898f2c8fc73c4c79347e19dd63c023e5c2b91da91f067608ed48a933b0476d453b8a9214ea3dece251c711eee7128e3e8f6f1e0c70747a59bf6383a3d1cdfb1c291e063c08dea88a311446e346f39b5a371a378c4511b811bae6d68dc08d071a0c37586f31f251a0e3418fa08dd71bac33f86f11ed11bae3d186eb1ea51e8e3d186e98dd23cfa3d1c7a30dc71b8c79447a38f461ade35b8f148f471e5c359c6b31e051e5e356867d8cfa3bb2356c2b90b6b) (ReplayFast.packedGroup 6 0x249267dcb4919f323a452e4cf788960cda47ac83511e933d65a48c4280b700fc02d4797888e10ea356ccdb18fa343435687e1175e1e5a535cce90e1a29aa679c0271c1533c67158df70f4933be555874f152d33b60428b82849b09345c847bb8f7609c25ebcb8716462f5a64bc10d192d33ae5548a96891f123c24983b2975f2ebc7684ce9a0262d2c80a45b39c3216ca0dbcb8716ca17b20d6c1ad036e0f9a673c6a5182e1aa2128c25504a2048266ec75d02962e0266dcde503c2379a66ccb870a9e0dfc29b4c05970e30143284cd78af2330266ac3750735334e5c48fb899a31ef429d4ccf8fc61fa25dbc8df12c50f861f08bb707c5333615488b69997285430f4cc9942a1062663cd0d1a6e15a429445239a1a148a662cb251db9330e485890d023d3306231838b130d301660284908a4715a42914cbf8c9a278265ecac91531198e406866298ab296462a8a5a912f227444b4cbb850e077c2c54c31883e30c25fbcb7f007a2d5a1edc2711c5238f21ecc3d917ee0f6a65cc9b5177132de3928a5e8257074c13d40ff825603fa138cbfb04e114ee5fd853a856f2fec15b473797f61cda10acbfb04291ab65fd86ac8f972fec3e5479797f61e5a65acb3f1885289e58a8a2699672b1c54e4cb186b63f2a657c2a704e5016e02d8032995b077c6104cab8e3e19e2017c3e3005e0f62654c28710a1329e08a828712f601f410c4ca18cd621cc4364c9f80ce018c5c085fb18b90e4e0f28393193b0254288498b9c5a16cc2dc898a99372d945c2838b0c6d32662a885750716077c2a04c978ac208623eacdcf0faa374264ac35b1f8d324e09f81229923017c031873f0e021c7c49b4c8f850e2dfa177c8a111260bba646c7230c19322e2cb85890b022dfc644cb81190f0a1c2ca4c858fbe2942641cc370bc932065c082a702be0bfa5fdce4b053639220fdcbfb03f631fe5ee8dc483f707ec6ee4bdd9b9e37446de8bdd1b7531f677e8c371df519c6338885498f70dfc48c4c79880a0eda63bc8a1112a100263acb87057e229a639ca41189a2912339c6730cea047a638c1a9034a2e4261cca9d18722a52637c59108d21862636cb8506ea31ae2218c1298d30a3c1d7c3af04ed319e5c2844b18cb260c2094c13970a0c4c6094c63850e25ec13a4c5d970216041aa4c0f970217ec607485183a6214262dc8950cd61b1262bc8a1054e20aa40fcb65112a19ac40f4c5396ca162444a8c518cd621b21b8c9ed06e1311656489cd0e8a1eba621c7251592295261ec88f0da21b2261dc085043130de1c78b848cdb01843364c3188522e42610c28904e9304e21184189823231c4524c0f970222742c64c0d943a277a5d8c21f176208820dbc1af036e0b62336c5970cd92f9670f82511c410eee5c183b917620eea39ac55f0c451cc639a87311c3e388470b8be51c15302e5918a3e980f1a8c05986a098070a24600c1df04fd2ffe086866296732e0c1f38b910ab60ed2340c6810eed0aee3408b3884e309c415d45638ac637725fdc1fb1bbd1dde58e87768a972c747d4445588aa3cf47ab45458a8a25442a58ece97f315147654b258a8a3b2222ac455164922167ad8b2c85370a6c4428b7e978f01ac5e34a7780ce29da5facb8703c22dc257dc66b15f52fbe144815f10a1201e5c18561100d04460888b7e9293110c4a448e39216238a451c75911452236335888d0da21b0a579c99b0ffd17164868af285d7019c175445f8bb61712180c45f07120c0427f4bed8e1e1bca5f5c37514692fa659e85d897cf2abc4f74bd78fca174a5e9c5df125d2f467ac8b2c979f0a2c1408b90979b047c2c0871f0fb62f125e5c5e312512f1e40c870914812f16381860c95e717d4579446b85d6047a234c46908d6044a175c06300be1f6c1754bc396a22ce25e0c5290f022efe06c89a11b7500ae015802d043908d646a8234977b2b1c4094bbb9e822ee65928f5508a92ed66e781bb1ba127363da89cc97671fb43f5811e975f3b945fa8ee68fd31fa433f4bad970e14dc5ff853c97571d7c54a4ba996fe05fc5d4817c974f20ac6188828917b1f7432588bc84632b1c1184ba3829a05440894031843200c410f4ba19c1616e47098e28957b2dfc2f18abc973f069c0c04b9d86fe2e6e2a985409733387c71085b710962e4a2d9ce2f0b66382c7094b9786f215e41c34b959032296a5c7c9b7130a048a2e2c7430b892e365bf828f0c1d2e2e04a861097132c747d34b7d97d20eda5bdc3e50d8d042e3f78b4116250426084810b14812de644a882491cf239c3154b77820e0a5c10c4b75955e2a7a51eca3d023d0b761db83bb00fa0b740894b738b623bba5b8cb3f0bc913e626b84f896df2e1c0f582c696d728545c18a4f86ea106240ac3750886293a28acdcf1ba207040e4812086ef0ddc16e88150a290f9636683e496d31b0c61286c696cf0864026821c886f2e1c2a7843696af05442e4484f970a0b0c48c474d8cea1d342fb884e87632e0c5ab83b095b32e0c0428ad90ac22d5e5fb83b296ab154c1d94b539412284c5c94a7791aa29dc31546fb8b7a23da341c5bd0df507465368f8d0a4207444a886831f612d4653687728cff3e34536867e8d1316f434446f58b7a1bd222aca6d08a91c3e290870e8a77254429d42b98a4225440e882b91db50aee4a882ba8f2314840e887911c7d)) (q (ReplayFast.packedGroup 6 0x3a1e1f28ce69d0b0a9c0954e8397f23b72740c5f312c539fe23c83a1058a2e2a73ec153195939ee08f8703147d0e5e0ef83969cf31f6447a880a9c6f1c944ed4cf9967e35d444a8d5f1ac11c5e59e8cf88e231c4438b4d759aea38da1cbc379072d2e865d08da09cef171408f4c09914e30247364e75981214da739c1d50dd539c676e8e6f9de6376a736c37f072d393e7278f169cd7154c042821c9cd3228413d4ca18fb23282733c5fb113a30326b6c1451ad9399675e8d3e9c1337dc6ff87a31c1136167988f44968f2d1c50f41c59b9e07146e84d3f8a922dca28dcdf7028f1e146688cf3028d093670f8e210a360932653cb85088610ea637c017002631ba477c8ef1709019603280591b09198e0f880130cc5324600a800d194d207e43a881e96d72dac5c24bff920e19a469f473780ce1fc4648446188c2076c5ff45458e6e151210ac2150a891ce639b87388e27085439c436986d21c4a388c3690e211d4668b87509c87345c78e4ddb9a2e3c6a2b1c5631a3907ee0fd8d1c856f390c15b4d1b9bb6346a4c3c1d9130d389e7138b869cbf397c5c24d4b9a962e126c8cac71b2136566ca8b7e9a8f351c5c34cd783b2335a64cc45d193131ee63d8b848cdb01643364bc780de2f1a53bc06514ed0dde1bb8b829cc7116c0a484e114212fbe0e98bee9ca339445c24d6f8fb635ba69ec62d1a791d36483874c909b1fac391884c8233045c08c4e618e462de2049c0790125397e1bf842711d92de63268b7880b70c7c02d4d538e46354a5a7c1451951051e5a7853a80b7051c02d47918f2209c272ec4690a6d04ae143812a9b0f23a46c34e5b8c9a2d2402a86c51462206462a8a5d0e3a23841f24e59811a047a72bc54f1759395614381df04f519e63908678984f0f9461383fa9a7334943d146f58dee1bd469c4e5383d633324d8c9b1110939461c58e2e9c9f3b147084e4d8b7238a2556cb59155a22043004e4b95ba278a4c9cbb91f963e8c37b8fb505a23f1c1b48992993f2e0444e8c9e9c9317bc3644c25903a24e409148ef888623bc21d43eb984a0faa723caa91979391646f80ed14b939065d1827498bb317471284aa9c7b299446f8a5c9c772e1c0f58c049c6f01cc036807115d138ce2a58fb885070a0c13f4e31924a28642834e2f9ba62e12713c46919b12f163ed8bc489ff11a427f4e258b022b8e4728ae29c4717c45b44e1d91d60f6270dcb811b7a26843c24b7396e6347a708ced91bdd38364bd827e9c1333c4703c0271c5137f65b28dfb958e37e6482872c993f1c7c64f40ed81ee03b26face41056d37ce5c28447045a169a6f8c9ad06a10ef604183bc804b35841f280249bb3376468d4da59b4a14ea048c091048137be7778d1e9bdb1bac6924de983c607940894de7953230fc54e4d99920a36626f2c71d14ce1c2441a86149baf34947004dd59a4a1e926e9c4470b4d35763208d5c9327264c2e1c6f50817170c20549878af2261a6e1cec71db112965c08581094931764878b8107921c8462e4dbf9dde347c78b4daf903229626d6cb7f050e05145d44dab9ab604fc5c74da59c16348c69b8d9f0ad22d3c3dec7bd0b7237da678ce011c162e847098cf09b473cac5dd4da19c7a09c26cfcd231a6e15a43db498788d2261a3cac7950a7536763bc8b8911fa34ba6b6c28703be35b26cdc5df125536666cc8ac7187e1cb26cccac70965365e143833a86a30d445c24d958f621c1c3034bc58e462f126c9c673023e17dc2c34d9196ca1d3c5ba4d8f8512172a6c6c7c11a55362e4728d429b13330c54f4d87879233fa6c2c3570cb9360e50e864d0d892fd60ef8bf483a3074420586890b85360659f8d009aff043430c4d7d9afa047a5bac90516e9207e3f7881e9afb04bc25b4d778e3e18326bacc351ac535966dd8d65170135ce0f087ef1ae30a1c13a4d6f8eaa1c7c5e24d6d855a09fa6b5ca23088e35826b2c6f11ac929ae3458a6a9a730b442e18d389ad32aa44828a9e9acf078c6aa4d659a4a295c5e04a1f943e17aa6b1c06d00e2355a6b0c0551449357e035806f1aad2b06035806f0e122b02076c0ed1a853576038806f07ca1b2460e80549ab7387c1288e20984f309c3644d579032297424f88df0e3a048a6aac1070c31354e5a482309aa31c7424f48a7970e0dfc4534d4f8276048a6a5c3750581352611683369a8f1f7c59f85fe9a13342409147cb8f9634aa680cd01023d350e4b18c1d12cd34fe2fb88549a7b1f7432e4d3b854609da69cc3690816264a69acfaf1f6a3252382c705081534ce3cb8b849783336c6868bc0956b336c6868ab49a5f33a437d41d198fa343466d8bfb03a134ae63e87e08573336c6868bfb05711e466868cdb0f211d4663e875088fb31f423e44519a1a11423e5cd0d19b61f2a3dbcd0d19b61eda3c2cd0d19b61e12378cd0d0de11e566868cdb0f292d3e6868cdb169d1e066868cdb0f0114a6686852883ab34340ea4d2599b603623c1ccdb1a1a1e0a5a6ccdb1699082666d82091a4337cc704436999d20da2205cce90815347e63e8f049a3b336c6f84d1b99b637ba68bcc7d1e0d343e5c28c31172210f420c444f8eb22aa45b28905089d342e2c48a9e9a13237c4208c1d12c5341e44a83e51a0b00943624d03943a17c448f4d018e46295267fca1d0bee257267ec50711be307450c896312ee) (ReplayFast.packedGroup 6 0x107255acab517822dfa2b1c5631b9e07ec1338bdb9b52369c5ed8dd097c7242c7304bcd8fde314a3c1c5891d9d19c603186708f031e043c142358f0208d25d8c06b1d012df60398e7886131f94184409f80ce027a1efc05907bd169602c85a487db0fb45c1410382063b2a15fc1e5057d05ae509816a820b003c0824b7b9d4a2e125a3c4e718692bfe7368b8695f730245c34397872e2e1a556c8951941094642482508127075c0494a83963e2ab2535c89f168d198e007866287ab28541ea408381062df2519cbe9170d006600d80190a29289e00f801d0a29277e3a284c285cb2e0c17283e9077525365638d68926f10145918ced16ed20c65638d0a87c30b641f04735955e1d1454c463f8c4e18fa37fcb231121143e5a5850e89c70a2c27146f9979e09ea24cc1e116962bfc32844499636289a20ecd651dc110365c182e9067d0f06327835c874b2b445ba430996ca2bea17bcfc71ffe29aa173c80318f50b06272873484af2dfc55785e30781027e5bf8597155e027a125c9710c2508ae05f8e588373116c09083a505ce12620d8cb8508921062095c7e5164617b204cc9d90131027e37f8abc8133103404c809f11422e041a2899d13360d5c2c08d77022e1c7c5c1859917c608ac095873716fe0a1c5d8412b868a35bc5c0409f81322e042068345133a266c1ab85811aee045c38f8b8318c22274326859910622f3439b8b7f013e04ac0e9824b050e1be204fcfd302a61cdc5bf4099881a0d14099899d13362e147e98099065a0cbc4018b830b7e25ec3278fd31916057c1ab872305ee11fc647827e81333f4c0af899d081a0d144cd83571706318404c85810e3e35dc08b873716fe2f345194099970630dc5c28fd302be0264282899d081a0d144cd835718c20b0420983a31446109450a841d126e228415782ad05460a9c4ef8599129a17f43268727017e02f462b819d013e266c206835718c20ab43268c5711420a9c4a68b8314460a8c15780990346069c6388aa9120a279c4e9813b109204842ad8308813f2dfc55785e3013e07f40dd81b903622e442ad8257150604ec18481209507048c48289ee926f3f4c1d18a151446057c1ab8937088e2e1249bc64d0802162462d86cd0d9e24dc4694a33850e193444e82f70b3220c409581d304961be65b28ee9043d19c638a86f8897b0b344828d9b11a5100e60b892c861312f420183d10611169648685890ce1122e5a9892a881b2e147e9840d12120c9c67f85a4881b10347e9848b0b4b2a2c5ff448b891611364888cfe87bf2b1c6c340999e06266c4ce8eff170630dc04c81e10fde175c5ff8fd319ea2e043348a83151602342cb83df16fe304c2d240999fa633d45c0815f1e06017c4cd899d1dfe2e0c6308c371e122a0c3b08a8b152202342cb8099011629741ef8b7f1826361c5c2832719ee31ac3268c3d064e113444f8a33199228245098a23062a2dea519c9291caa28cc2f6444d984e113466489ee98272e147e9805f11420ab46c38327089a10646098a1513de309a784cbff1e050bde45082a705ed3c0e6a983449dff3f4c4868a891b013bf65638c388f3b1e740cccbd503313bee2318ef9958e115a1f6c08307da0eda77bc70b164603ca776cb230bfd3bae3858b23148938ee5c3838b1c753ba620285530bd909160e9828704893b8e35486a3010e28541d94cf799ee2e1224acaa909293b866dd8b8116fe369c2e38dec98770a242a981df18753b5e0ef855316cd1fd646388e68d132b5c52a42f18fea1a2211ac7831b41046e46a83ba8233046411a82f10235302e3858c0a8b5724942d54b7d97062df41da4e199bfe38644c54ed39212104a767c3c91b253b3602f8936805f110c182802e8f07148c3878dc51bb238043c18e4d0f212f4e4b88bd2815f02bc0d94ecb907e2002637cebd1b1918fe31f84be9047239441142bf801a0afc4dcc07d0c2114566e78dd10a2a2dfc2e38b81137231ba5b8cb870fde2dc2764cb85084e0dd41d14ec3920a2b1c75c4ec183ba29d275fc1e114e93aee0f38cae82d721e458d816a9d7323a450e895c9d5f2cfc32088308b5716ac75747918a461c3c6e28dd90dd634947048df70f0b1e143c887bb99e61eea6c7caed1b1d3ade2f184828f3b22843ce44e38abe138a75ac47d0ec923c615188f09d5b178c7564eb390ea3142758c15f09a931be0d88120823b2aac51f4105820a04746374eaf8c4a2e4a3cec7270f3a065a756c7010c053aae0f2851081471c1c5338a42813f028c04f86068b1f22542c74c0382be0ab46014ea992e22522685c9051552342a714ce29056d09464228c9304a130d65588de694b3297461a8a589ce32c9473849378e2a1bf449b4e7980d61c2473c4e61969224346618bb31cc1219e433886b15293a9e326882a9d4b108421e861e9d47177c3514ea1970e1fbc59f81b69d3f242454c4e9d9de61d4274dcb030e59367e6918d371b3e15a474cccd10b72146a3dbc51b0f6e3a5e2dc8cd09b1b3b442d88d8c9d232cfc5c0872506ca2b3c4a580b11d213a565c288031a6512c666184b09d27111c2d44e9194b6276c45a81229ab725ec610449989c204542b0849886d32e3c09b8d5a857b0da415e4e81859a3a02747c903120e39ea746c6470d7d068650e81a09d172e2c4014943859a21044a148859e822212744c3791151)))) (q (q (ReplayFast.packedGroup 6 0x3ea66dd8fa89bb739bc6ed8fd7975e3b62014cb7f050e00a27eac039170926e60a9828704fd0dee04b837b137100e619384430071142e193850b1d6138ee5c385791c752e5e0f58b969d4b375c52b8bec82332dfc55c8ea48087048402180410231148e2918dd91a362f743654fcf855a09ca0cbc1971701037606e866b0daa34127e4c405164612427e2ce6109853f0e69c8fc187b63ddc7d5c0271f55201e2138806848b369c1228e0a9f7b34dc7de4a33868a28ca7dec5690de10be66ec8a6f03a9006e221801b05f20f827dbc427142a28027d9cdd514de3d82742c1451d09181e38380cf0c0d3ec607880f512593eb643f831a8c2b211430a4fab9c1637520eac1d51bb2346c5ee8e729f533e246e28d1b1eb636a47394fa197da3de66eb8da90b8e3de46d34b4d969a3e3a228cf8908a1376e77a8dda9f3f3bd47214f9d9dea1d427cccef31c851cf65fc873c9f2b2fe476f4b25964a1cf2715cb251dbd0ade71582b69eef38ac6d045638ac6380a0fdc1fb1c053dbe0fd8e04841307ec1044ab5956a1e8a7b0cab50f492fb655a8e008a47148c5f6470f8a461c3a0eac1d517d9020e0418b82971b05145c640ff974603fa3c2cf6f17011e063c087849d9b1fc47664815864e2052765c1df1eed0b0e7b08b8483cf0b0c5c2414f829e079a095c12b170d0b061bc8eca853b0a74160467180ce19c27c9c7f119192ec60348bb097af2f5c5c34b7196e22e1a44dc38d1715039e450864f01ce1b222d2cb6311350f7e02f83de80c301842d2409f80c6027a7c8c903104504160ac810497af2d945eb48bd933a22f27c7c7311f1d3d761478f5c9f1f390410a4f8b95a212ca336c9110cd93e260ea870e8b5f2d942d7466d8bee19b2716ce0b0b7238b25b8cb6516e13e1e1f58e7484af2dfc603825717ce048a15fc013057d1e765c088a10e4e1e725bbc0850aa6078c5bb4889810a2dda03dcb85071631ec444807a9d271ae44a1440b970a3a4a178c2f108153e165c1837505c9220e166810311053d3e7a78b809f072e147c0c4430b510c3e1c582c8815702ac1874f7f88220f527becb230dfe048c6268bc69e073c0c4ae4c078bc6301a7bdc7d9112a20727bcc9a117013dde0f08a2c9eeb2e1c1c584908587004c00682c3045d1a2639286889ee733447b8c0190faa36aa7b7cac91d213db616887109ed72e1c4ce8ad280f7200c03d8664997f2d2465f462994c218a22b5cab9122d0cfe5c1807d067d155e2ab856a9ed30b341678ad70be62102212c55f053210943114f67944610626aac46d1ecd079e23c8d5481ff079c07f81129ecf077c5cd4aa395762a8c54f4b9b86f22e6a0cccb7f155607f20cbc199032d3d960a289f09ec725ec2884ea796823a9a7b0c4471ebf0e2419b427d828a09f27aec153075d3d6e5c08dbb0b8e1ee2720ce191be90c3655488c706191fd648587f486970a1c720421f942a23b2087c8d5069501365bf810f009a087a7abc4050aa63a827aac8b11e51020e16c808302413d4e2028b231759107620e87a49dbb191c683473d8e761cf45d78edc9e9f2b5c60746cb8a461baa190c64d143a1b2a081c96f12da040c19088009e9326dc4c28d9a923f241448f4d9b859a366c4e94ac5919a29945624e8197a625c42ef8e809d1b239433947b99b8a3762339c6731d1a047a068c0c301a2127a150c2a105562e420e5c1cb0f722dfa5f3c5e317cd38b670b8e2c9d6f2abc75b4f3f9da238462d88e1094a72e1c1bc8a529a9f1f546a743e186ea0f82677cb6519dd1e466de8b8116fe36a43c84f3d8fde17b279dc40519da0eca65bcac9196d3cce40c8a58973715d45cd443988722e1a744ce89170d3cb648289429e4329947904f298dfe3c963668ece9e43299c6b04f15866a2c6c3004d0b8be2342a026c04d009e05f2789c8d51dc53b3e4398ece9e23047c46384029d4b3a945bf4f0996ca2e1a781c0a112cd3bfe5bf85e30c093b865b28cea985f287447c401d803e00745bf810f101236b25a1cab11556205a562ca47185e290a50fc75f1789226e5a1889b158a287a3c8c9a10f2100a608a80289daf1b3c2ef8ee29d671d3c759411196fe13c45bf811110220b64022885c9d9f18cc673474996fe1d2455ecab90e162af272bce57170d3b2e2a782c896f31fbc5bc45ad85d216b2421cb8306ea210a752c5e30c05261e1c58986973f01145cf4cb591d60c1465a4b8d824220240208b8c9d03313449542c1886a0b0273cca230c3d163e50e858e859315d416444398aea10e2058c82d0162209224cc82f0932209a402c37f10090c6e5bf85e3063539d640e8939135e34226a7c9a51a9e1452736c1df14e939863a7874502aa32bc5c042938526188a71ecac71c793966450889304ed042e1a2810a9cab230c1664e0d810a3b5a21bcb8706fe2e1c2c884369b0f2ae46054d65850e3832685c971059d33fe5c28327194d25964b8896485cf0b9c5c24cf58e162aac0794ca1958e1c5a647cac7152930f661e827298d72e0c1ba83ec98c3018402c8a7b958e29ea61ec8a1181930d61668c2790321c7452f4c13977212147a04ad5970e39d4248434b8bce0d2c4974a55969615d452a43bf95aa0efa604c62d19cd0efe51083be97d3200c19b419f970214140cf4403880624c24ddc2971375008e011811297830524508441d8a46) (q (ReplayFast.packedGroup 6 0x3fa45c1409d96463664335812b10da12a404e8a81158a3d541f28913173a3a3a04ec12b10da12a45918d990cd6067c04e8f7e880f2cfc73a8a790dfd02767408d9b189a0272161cb85065a0b0a183c9051b322e1c67f8b8507162dbc44a87d9011a04ac0f88651169624e44d782cf14460c1c18dc5a917050c1e5c28b8707162dbc6cc8cff025607c43288b4b0fb2225449c89af08723d4c7bd866b143e38f456388ab07ca350c2ef8b9d11ca1e0a0f8ccff112a3dec5c2838b0fb207c40f98803066e2b1c7548a1b1cea2064384850f18e5067e685886d1e5212a4420412b970636640cf82a70256057c40d419f833e2b1c1838b3f0fb204ac4828b850b523aa444a8e74860f04ac6cc8b871cae07c40f982e6833f3e0c095cb850cd62e0c0958407060e0dd46cc8b971c762c8c3f28fd51cc624144ee81b702d62cc459b8bc7066d04ae1ba84071b322e5c71d8fd5054e21cc0af8909063a2d3c5bf831b02321c2c55c85e310d22c7c77f8f7d02562cc459b8353033e27745e3861f142a22f43a486a0880f19ac5c184370822366452c8351066e352c50a8a23088e2b1c458840719f2398c5f14407912a1f645c38407011a2d2c5db44379706366418e8327065a0cbc48487d9082210dc59f8ac710da22544e88e7512860f547404be390e60e7c48288b104ad2f1e5118447111a0cd41674bb7984a2de646f8310844b237c4b5822491eb23d475749b59d7a3b442d88e70932726d44c94a4b9d8a3cfa17fc5fd0bf60bfa461c8c71496240c1668402917b285421189031821224641888ab0d9e2e720cdc9a50faa066a436c66b1e49208679187fd0f963cba403cf230ede1d9479784851e1a3a8a3e5cf991fae3e7a3cdc2cd176e048a339c4470c3d196676886379d0609a2314c2cf12c6288c70e43e3912a19ca172cec71c210b062d887ca84d316c4737419b992614520cbcfdf177103ae6378cce815f2e0c7878485199d02ae5e890011b39028655d8aa10c5102765e382cd11222b1c5408d0881372b1c67d408d8fb219ac5c189dd0aea0e5c439889501d62e0c1bc89dd170a17f45b28b2310da2084046879b02c21d7c04d8b7f17060de42118ac7120a2d1c172409b95522b145608197190a35ac45d80af11220274050809b173a02ac7884197990237f2075cb830c6e0de44ee8575112a21cc2fe845d0a9e03ac16088070cd607ac436882113a21e6c477826916fe066c0cb8ac7120a0f8c32c8a231aba250a31bc66b1fe222543ec8b49118608c45c18b8506fe21cc5bc8e5f043e18dc6b388bd02452de63ec88951692230c1188ac7120a340a45ecaa9158918de2a789dd10e61f6444a8b49118608c41bf8e5f043e359c091863710e61f6444a8b4916ca2de445e886d0e462f8c0468589068a22fa52cc44314b13fbe59f8e7494b30c9c209479f8bfa1c9c3cf819c93bb3fc444a85f70be23dec40c87d9158e287c52c8fef13b902be3ec80ae9d9f178c2b540af906e02bc7674ff1860e2d3a3a4c62d0e9112a603584a885f3371417c4231969224e2063c8e9158e2974063823089db23d42764fef9aea23d432381b29dc324147704fed91aa0ba420144ed89da048a7f2cdef1f3d2c7e4398b5b163e18027beca0912da24aa751cec51d453c562b48bec9d4b375c69c409b813a026a183cb7f0e160c1a0a5c14b0292323a31bc57508ba18da751cf951bb536be58c8ccb1821210653c884082332dfc385811897572b1c5d54d67813a3a8a64dc70918e5026e04d86a898b72e0c174854f076512be035806f095301cc7be42e59706205c172801d0aa6020a0cbc4a9095e065a0cdcb81028a20440cd4af392062bca61acfa91b762e0469b8d230ad21bc47524c0988da36ba013c02707b52f2e6fb8fc296ab02145aa4b9d90e63022578ce2d1bee3862403cb65170e15d464d466386f20e1a2f5c395142a2f2a1c1c8031cc5049e4038b82821335fc401404b958e3f9c7c88b031ad2055461b80df01b62cfc5c288e515e204244b38c350bd63f945638fe71f222c0c6b488e501be042459f8b8501b630dc5788967186a0554583847900962e0c06f844707062854608812716fd012e32086cd009607c462d8a131fd6273c43b8b9c809730440258b7e8bd7198c2f58ac317a722842004b9d820606ca084c8e5170a3e4406d80df186e3f9c5638af10212239459f8fe7170a3e4406d80df186e2e0c5638af107aa147c61a8a2308260cbc5818d6902aa04d42f585911fd52bc678183d517a517ae7c880df0cc623945c28b03160e3f9c7f2815f15860d3c5638d430c822cfc0d9883f108e077c65d827516fe0a6c6088ab91e2a3dfc2f54ac38c8201c4037866b1a0d198e5c18b851a66200c04a82be824f11e40f18b9d029e1c9c52a41099fce3f947c88c37160e037c06d8af1170a049c0ad8479167e0424025412796fe30441ea410990320424331404b9ace1c9c093804b1fd602c2331c1f10cc618643938ac29fd7228444a82729fcf2e0c6a54fe597022e147f58fe503e207cc401865f1fcd3f965c28fe508da2e745c14feb8aea3f927f4c4231ecd3f9e4878ae29fcb2e047f1c8e50d132cfc3444fe18ad23d82579c8c715e52e9e33583fa8f3b20ac5d3879d10513a9669b85691d493f7e79189b495a72e1c1a28ad29fbb3a747eb8f9c9fb7148c7eccf5b1b51) (ReplayFast.packedGroup 6 0x23541e683b4812315fc0e982a7025a091c04846638846293a294cdf71b4e148c6ff8b7f086e14a42a1c3db15c237dc7e183db130a066a1f6cb8306ea15841f688430241142e6a7851a89f30dfc0af8463064e142c33184f90a8610fc26e857111e21be22f5c8d50bd5397650a8c6a9caf37dc72b427d850e09f272bcd391465392e0fd886c9c3b077c57d433f88460cfa225cb85064e112c20947b38e8a21f43d98310999f225c2e28356883b348c20e437b9a4634dc1bd4ba39a463ef239acca712121cd259bcfaf166d0e065c08380883b34dc2b4841c946738a47d582b6943f2e0456b8e9085cb0b9478b485b8602044a37acbd11e46333c2ab4653913a2b5c59f8d571aba190433483af0665155e7d288c3100e1a042ab835b0ef5155e65885570dea3e6c7d187fb192903fe18080fe88d30d5c51643f397023d3c158858080632e040188381913217ec3ac885a86fb348c7f042f79f960bda1bdc5690d59068659d865281cb3e94461835b0ef628ca026cfa3118639546588a1e8053054c143856109c201340144031970200c40728b8706f502ae5c381df170a2bec1ad8faf1e9a2b447e989b5096606843a28f2316fe12142348f9b01550dee568890513be2dfc6cb81b98eba3e2a018c0e5170e32ec708402982a60a1c08a8029006206e215ecaed06f503a63bd82bc81cb392c70e80e501d22e0c0f3cb8508460d42074cb85063226b45c08b83170a0d2c20a85bf0c9e0fca072cb83170a03a44d68319116e0d2c2df838101ca169a074cb8508460cac0f383a306fa0d2c4bd8ba303b61d2407484009c972e045bf8e4b12b10b0676882c09c973f9c70ecb811c3a25645688aa9120a2dfc54c82870eba0ebc70e8b8115a237e45ac8b5f12b224145548a9916fe22743ae8d730562392a72ac35b1135392e4828aa90b02231c712c40302062b3a70ec9051e9e2e0c5c08e1d1c222e1464881dd03b6200c2098a2307e6191c7124e1d970a2e0c7088153050e09d40ee81db1006111c2094e1198ea2dfa2abcfa511860e4437b86f505a234d43888c990e0907d65c881f50aad37f65c283750c0d340e3868fc71a0537961ab8fe299230a1c2c5433f97060e0419f4c7597021c9456b85fb113a0ce2525cf4d149511a65c381df0ac2365c6488151029a11a463a4daf8e1e3f6a626c9830886105a4ecc061189a27647424c4d989a2e1418dc443063531366268d9d9d922e0a17bc89b05ed359e09b84ec989b31345c387df00c227644af88a1103a2b1c59f890917da31cc5c14d3b86ea2e124ecc9d91709340e3458a7893b32e0c7c0806119f22764171c2a705c527660308c4d170e1f7c4828b8319f22b1c2d48ea912eb3fbc5e9444d868a2764226479f8f3e25d2142c2851a7533ee46a82e90e162c8c08e4cf9920a2dfc557816102be326e5638a9899270f54685452d8a5a1652640ccd315773f4c55d4c73944616a2626c0611cd92fb66858f8712852f8e3a28e4697af2cc42914b1f88722c7c5e3cfd30ded2ede2a78e5c973b223c1b84b97911e227c5c94b1f907a2c7a5c6c0c310512cde669835b166d2d562d88f98955b21045dd8aac966f1de455d4aad9c662ab215ec77f05792cc653787b8963f206c38842e783aa29bc17340ab8eca248c5e180aa95772104556cfcb155a1c4255ac77d1465287e3bf8a1e955b1bdc40d4a798e0a1c4252ccfa31121244e76885b10e8d0af615e8fcb1225292e5e18bd10ef2334c519c77f1f96287e38889138dee1c1222acf4108a91dee2a5877a9187152c7dd489b97121dea448cb891f7521c67988f4684130824399486d84121cc23bfcfff0efd1c367ff870c8e0b3ffc3824841a0021dfa41ed0010e19206e80087048fcb021c25f462992ea18a23a4c00d1c951bfe5198b868ce72e345bf45ad8b5a2e0a303c6731709143e0ea8f14874b1d141d2401f96aa2e0a00dc01f003512a63038b7e88a3019c766437b83ae0dea21bc407156910962728424880f148c5f6432192b236f2188ceb716fd0c1e5c2838b07a2187a03dc8950cd601ea173c4511bb108c65508abb1bcd06de23e876c81db3af4525409d969208c472a407b8be21b3c190406197063664030809d099e3b22030cb83013a3664030845b1a9604ac335846d170e2c8c55480ec80c301846c8807a82572e1452c407b80c22cfc03d808d8fca2c8c0db407b9b3233fc04e82e680c3366404e8b8708c6023423c8b8519fe0e2c0308b83123201ec09585a880c336645c3809d08f20c1c438884d0622023467f8060825724245118f7b02550c465c2838b1ca219cc74a8d33088e28540f9889b1212178c0438daf0d410c1e6cc809d170e33fc173cb7f011a067e6b6806082570b3c685812b03e60b9c5c1412b859a04ac6f28fc916960342030c895099e287c56380610cbe3a34188412b9032326c166409d813a36447448b8281db21b44398b65120a230c5568bcd151618b45ce8b7d0d9e0f94076883c813b36645bf8b85060e0274273831d158e2f044ee819e813b0c1c5c28d9902be04ac153809d1b3233fc4eb8c3717ad027640d809c82570c1c5c28d99025610444eb8437080e242448c8b82880f22547bd87e5170a101c754831a886f0c1c5918ea11b3219ac09583071ef62e1420889d700962c8c5b28890833f2e1459f8411112a35d46af8e2f174e))) (q (q (ReplayFast.packedGroup 6 0x1f9c60943d9890a3612055c4850ed900be5c180ab005e3662085c8950cd6042c2248d82805f00bc2368b9a805f2e0c5c2838b158e24140558d99155200bc57f88a71696133c17883cd01562e1401782bb914e0aec6cc43cd9586366c188ca1b199100be1888ac71aea02ac6cc8b650cd6012c59f883105e23b74055802f062f0e046b64311970a02ac65383271b310bc65338d5085770dfc23c8d33100601f474540ab805e02ac12bc14502a603ae66e8f8b170102ae0178d9680cb15a469b8d231bfe0b9c61a402f97060194017855306f22b52032c0650cd600bc0328b851706229c05580c11b3102ae0328b7f0e9e21d418885e30d460294482825680cb3af4691870f1bee392c0fd8da70a46386439c8e351bea2c941ad8faf005e37fc5bf8b831e1e11f40328b851e9a0dfc45380eb0cf6087c18b80c11a9a00c44da80ab12123f4c5638e951b7a3f140aa86cb1c163f3c7098d370a86117c0768c6f1e2e1f9c4388485007503ae0178b8300ca2e144538b7f0bc60c3407582bb053616545c0878485772dfc2f1830d00ca2ae415d40eb96fe2ae407582bb8cce12d42cb8eac80cb019414d8b83005e2dfc5c288a715fe03ac3c2852d170103ae268833c80cb3af4691870f1bee392c0fd8da70a46386439c8e351bea2c94787847d17060d6c7d7802f16fe019450a8a1314122e147a688a715fe2d2c0758b8300ca2e141bf821e81d700c44da80c11fa63a540aa8fcf1a6e03ac5638905018e23a450e8a5d1e06247c5308a631bfa2e5c6ae40eb9ce23c8c076848512463c5c795803a8183133c18b4065970600bc5bf8ab90bc6301c5c28aff1696241456384bd1d0203045ca403b97a21db43408779155900be0178d9116fd00be5c1802f00762dfc4828ac71f8900d61ab83450c7d00be75e8d230e1e37dc72581fb1b4e148c70c87391c6a37d45928b7f00763c3c23e8dff1c16384c7e98569170a121422584851d7a348c3878df71c9607ec6d385231c321ce471a8df5164a2dfc01a803b1e1e11f47058fd3170a0dfc2b48f9b1572178c22180651a6e14a4751876d05a23c5c6c282bb005e2dfc01d8b8506fe154c0758b9b08ea087c6538905114a0f344c1402f9e463cac44282f1173615d4182802f17d611d41ec83e90c9e145410f8905061a27bc1b48f4d194e32e44c186f502621ab42cb89151b7a36ec54c8b0515f222743d08824889700c44da89591b7a1b2c2a180ed1e2e361473a8d3708be31bc3f3844b16fe19b4018864d143a2bcc1ab8b41120a3a5477e88f902aa2d7c5ac84010206315a225cf230fc611547a686f485e3348c2b48d3705a23f4c7d7835b19a63d343bc899285a33af42948ec516fe39944ac8dbd08bd03ae5bf8e95120a19b44b48ac715e6354c2cb83571d3612d431f406580762e145bf8d330646019201dccff0062273c67f803102be3d341878d371c6a00d47cd8b7f1572178c2428d551f5e012c0758f23143a19347f58c3d13ce17dc1ab803b0b321c8c25a80551cb6253c48b40eb86b6348c2b4852901da2dfc7878f171d7a3b143878df703f6369c2918e191bea3e543e58d8517a2334c7e58e4b0e722c947ee876d17861de465c8fa31f6a3f1c34582d108961c446de82f101d6117e6fb8da71c163d845bf8f730a35112e39b82b11ced0c3e4f9844b00610196482851717c63a845c0403596fe00d45c2855117060dfc187806483a31c047494065967e2ae42f189051c7a3be4563874b1d36357c7c883e50b2e12d40328627059a12f47f686971dc500d601a8cd7170900d65bf881f006904265308a63172e3c8201acb7f09f23c3c6d38d2308be36f43658df70a4637fc7058e131c6a150c0768f170e6a057c7a68b8508c62e0c4028b4b0e1e07ec70c85691b1238ac15b89b506fe16c475e8e4b0e722c947688cc51d3a012c69b855106b60c3c2428faf1b0a1db45e886810ef200d450a8e5d108614546cf8c6f0fce2eec7198fcb03a22e0c1e88cc9158e04220e8cf230fc61fa471e8fa506d2074201acb4b1572178c1c28a37119a00d424f84b50e3a0f94351833c89f32e0c39a8b7f170a13e26c4cb7f0e6a207c4f9445f96fe256439a8b8519ae2dfc5c285510e6e117c5c184f9903e13e222fc89d009612d422f830f023e0cce323833283a334d434581d11ed91e164828be28e6b2dfc5c08031170a1cd42bc8b8116fe2ae45c28745113a1cdc2a8830f0f091cd65c1837f070e2b2439a478597021e1456482b1160a3622750caf71f9d3a565578ef89c57348c69b8ba31f65376e7158dda973f369c08a84f1050e05145cf402388c22bdc56e80229bcb2b1c59f85fb0e4a379471b80b1188911365638a1d11d2354c2268cbe9d271d2c7c9433f97060ba419f4e8f970616b41e386629d1b1fe44ce85e49ce3348c7384e7593e624142f5cac7149d0ed62f583b49a9f0514731832d1a9d31962218c649ce315a42944e5f86ea111c28b8be89c5305146cb4969967e24145638a1d11d21c5c063864d1aa60b344b485f70be20d1409180f913c1388e367824a9a9f0cbc63143d78d9e388a119c4b51fd61c8c33880b11d262092084c3d7046616fc084424b8be2092a527ca4f1eca2dfa527caaf13e2058454c47278e1e37dc0fd8da70a4638647148569086d1be60a482ad1aca0cbc20941098e4e04221e6c07d0b7e) (ReplayFast.packedGroup 6 0x16dc762882119721bd46378cd10a9e3a6207dc2870b1603ec66680fb1d0a2e0411d80fb1d0a2e040178b87050e08e413d88a10bf628741f98378809b0fa402643f38c920d7207dc239005e2e1c07d8ccf191108e6648802f170e0fcc5c28e8517020a1c65a823904f608ee66e8f8a847308ec11c8a6917050fce0178b87190e2e0444e8b8115520fcc29689051f22231c5af8b59160238922dbcebd1bee01945d18bcb1d8a15a469b8aa91a4634fc2968ef9120a334428d8b5f16b2153e7108da90896040c3b480a08a1f2f4434084d19c662ad2245cb850886352206bc89d01ad0f862038e12861b006451383e081af1f7c2fd8ad1120a2a0c3e58365159e20747b4879b0a1a288435885df0c261f14718409f8c5a1aa201dc02f00762e1c04f8b81061a035c65740fb93361fd206bc03b17020c347e78aa9120a00bc5c387df061a0fac3c287e6807700ec2db8c9101f500ee5c0830d195e3c8c2458b83090a3c3c71a8ebd1a461c3c50a8dfd0ad234dc5c082e71ede21b43898dbd17463e842d98df5164a11f43b2802f170e3d345c280d71c162e847628ea312462f44340850f1b4e13442a78d3f197218147e98a91007518165c28b8306ea12147878a151e463d3401780e50fd21f8c63788ec8b57241455489a50faa245a2a7c7b70032289c1f6450f97020c346b844f98eaa19e2245c4f9091632442db44f981f6122e5c0848b1d0a127a245cb81061a24147408aa9005e2e1c3ef83eb0f0a274a080c725167e38dc0808b9488672e140988c651705027e1d485c5013e266c1a285810cf10de6579804a804b191c0124315895e2e1a186c161028a134206bc02f170e12bc06b430780e2040206bc0d7005e2e1c6488b2316fe13e443f8cf50c5a199c74341018fbe1a5a075c6330d9a23ca06bc0eb01ae03ee7c585b719ba35c206bc02f170e2d7c5548b230fbe32245bf84f909a221fc2f1870b19ea3bac3168a8d0c0a13b440580fb01ae029c080848a82333e6c7d7835b149503ae0178b8700772cfc28940398e4a2b5c3d7402f807600e40178c3f00c23d3a01dc039007600bc1838cbb0075027e3fa85810cf2047a01dc03b005e04646cb814501d5012e2c08f8a807700ec01c802f160634f404f804b013e32ea025ccff00961e8204fc03b005e0fac01c837916fe00bc01d8b03170a2d7c57c8b05062a22744478b81013e1e14060c1611d29027e5bf8d3d013e330c1c5830d01810c5601c8379005e00ec5818d3d013e330c5c2838b061a10ca060cd3d155e178c541812301823ec445f8a090b2e0c5432d85aa89f32dfc6c388c70c4d0c36186821f192510ce017803900762c1457c88d706f2027c5818d3d1986048c45f87a0870f305c7f583d51462245a1bcc03b007200bc5818d3d1b2e051466e8b81195608a656484b0807708a4017803b00720c1e54884d0845332ec01dc02f070e00ec2db84d1018f1ab45c0403b870e2dfc0178b83155e24145c2837f007608a42a78cd9180a2b5477d8b4b02aa031c61e85f101822854183422980760e1c5bf802f17062e1455789050bc63df443f809f0072134424f870b150a055457d88e9045210cc1f28a13143a2414326809b0fce042431988370c3612d44e588e28183178c43f8be709f100ee7a68387005e3c3c71a8ebd1a461c3c6d385231ede21b43898d370a1e16cc6fa8b2508fa2e0c7e98f23023212145d08ea3124603045298faf06f203b478b8f2b06b600ea060c387005e2e0c2428f231c6a348c3878da70a463dbc69b850f0b6637d475e8f0f170a04645d08ea3124621b43898b2508fa1d947a68bd10d020dfc7e98f9b06f22cdc07680c0870f38a47a7823399ba365a0d0c64711ca1292060c92317a23e6c3b28bc319723e8c4618e5519622c7a01ccb85034203042278038834300bc01c8061170100e601782330b6e0684060802f0af200e42578cc11bf500e6482802f0072030411981a11bf6394c1c5857917060e1c02581530bf62b5c4a68aa90eaa160456284b50c5a0f94673829b04f6228407386c90c5218f416641a1818200bc3ef82330072210c44e804b159e0ac456b81a1150624142c08aa31c61210e482849484672e046fd8233139d20162ef8e2287d71f7c59f83eb13a11f9e6cd8c17122e17c461e4233818200e401782330f9701ac48287df167e2b1c7c347a196fe027c6be42339bf608cc01c802f170203043d08c9904651e865c1854f07162cfc4828ac71c8a0f940af87df15521e843198641103a20dc30d8e2911420fbc5bf827b041e0ed23d0c38b1b36250c50a8e788f0b20747f54233805e03045c1837f15522e046fd815f0072012c56283e50aa61b2c5638b3f120a1f7c43f85e31b0e08cc78946cb96fe365a060c02f018201843658b8087370e6c71646cb8eb22532060cb850d962e0c0608dfa8e6b3c8c24289b08d972414563872d19751ab60aa8fce8d2f1c9444e88f4807300e45c242a185420a0c5c840399bf600e233dc66b139d127e5bf849f09a1189e5bf859709a116de7d68b7e818300bc5bf84d106fe127c06088a882332dfc43f81191cc114b64828cb2861b2dfc2f1887f02320c342cb4379970600bc5bf887f06f2046424f821e89f3048c319833089a32af45bf449f8bc62804186862d0b2d112e70f8e210b6e3d244258b5288932e3c4c08b9887d3)) (q (ReplayFast.packedGroup 6 0xa45c08b59120a01344828b81006a27cc2f5404d9942354c563804d13e6293a026caf3143a25a425a844d007727b408440358362241455480290036077c5c38b5f16b23af471a8d230e1e37dc0fd8b811b7a2f5c70c8df51da233147258713164a16c474e8af31e9a2e140e98e0b1bfe384c5a081e11a6e2e8c2b4864d143a3ecc7bb80ed16aa02ac01a8b810362006c0e98a1d0c9a241401481df170e2d7c5ac8af3168207847e9809902be2a4454385051d962c5401d8ec311f217f411d403b97fe19344828aa916fe178c7be80e901f6047c23f80bd0692066443e8353066a1e7a01ac035134201344828aa9170e006c0f08b151e1e3c5c1ec803b1f3628ec201896f020625b45cb8ea6809b3b2c4ce8f0f1e2e0f6401d8f9b1a9e3b0c47c8ef9020608ac41440358036077c5c3803516fd00ee5e886811e1e382c01d8da91b3e31bc026423b82061e720d8cb830036076c0ee8c65170903ee50e85e30cce18fc1eb856a81d32dfc38384a9171a0662014cdfb1702006c0f081df170e3c3c5c180291682179404c89f3006a38d4691870f1bee07ec5c08dbd17ae38646fa89b50036074c7058dff1c262e144f98569174634dc7d98f7701da3c5c1ec8e4b1d7a1c4c592847d01563d345e8868103be2dfc6d489a11b3e31bc07440299bf62e044f9815f005235a44ad8c0d18ed00a6691870f1bee392c75e8e350e2607ec5c08dbd17ae38646fa8b25003607840e981df170e3c3c23e8b831c1637fc7098b8513e615a45d18d371f663ddc75180ab1d8a076c0ee89831682320c21f85e5133a02644cd8aa91e9a2a2c549859714d62dfc6d484251342367c69f8f1707b22f44340802901d30fa407480fb1f36059e6a78fae8053006c0ed8b8503ba260c0e98e0b1c6a37dc75e837b1e92112c50a81670362093200dc0291b32006a07dc35b0a1d00be2df880280532e0c07d801b158600a45c28375005e087e5c38b3f05e22e145548905158e12f450d8cca805300a407dc01b01f605ae5bf8381170a111c16186f88053006c014802f02572e1c0308309170100a6014801b005e08e2014c0fb1b52348c69b8df70ad210dc00d866b1e1e3af438785231ede21b470c8739170a0dd4242802f170e087c7918b7f1e9a2e046de87911c36268476282b71bb62c94491847d17a21d94340812b01da2b0c65c835b077e2d940b58aa91eae24144a68ac70052215c7cd8fa311860bdc3fd87e90fc631bc11d8e0b0f2a38844db81031a12100c46a8ed684772e045a740e99f46230c1ad80e8843f00bc00d823901f62dfc5c0821f003600bc08cc66b0b1e17dc08c4239889e2e1a10fc2ad137104663268895158628745c38af316ca2aa47b58ad3179a16242288361097903ee00d802f00fb36445c3401b80362e0c187801b01f62dfc4ac8e751701006e07d8b7f003600bc01dcb87006b19b44828af3143a2d042f18ac711d2074425a803507ae309c2b54035806a047a00dc01b00760c3c5c1403b803601f400d80fb16fe00ea03ece75006100ee5c284471706145c7698c6717c62e040ac8fce8037087c7cd8f4d1d7a00ec07d8e351a6e369c6918e711d8a1c3c6fb81fb0a4638646fa8f95003603b44108bd116fe3c8c65c8e4b0e262c947ee88070d020d6c3bd802f170e2cfc08c8b83090a3c3c01885690cda074403e8faf1c663f2c38687110e0a1a2c69a8fa50fd21f8c63789cf08be36f444e8de480fb24140af8b8516fe2e0c1ba8461139e165414d8239182222f41cf861f100616ec03e83c5072908e67f58b7f0cda241455c85e3096a0d5c08f8d5d0902191c1c384bc843f3d3475e803b01f638d469b8da71a4639c4762870f1bee07ec2918e191bea3e5400d80ed10422f445bf8f231972392c3898b251fba201c340835b0ef600bc5c38b3f02322e0c2428f0f00622e1455c85e31f46230c4828ac703a23f2c7be870d0e221c143458fc71a6a1fec3f487e318de087c6de83a50e4a22742fd87b30e8a2d7c5ac87af1b2a10243da8cb70f36239425a8d5c843f057c07d8b7f00762e0c2b48d370bc6369c71a8d230a36117c00c8a270b560a9c33d809105fe04843668b6905f6288c1864119807603ec71a8d371b4e348c738801b01da2dfc7878b83090a3c8c7a68cb91d7a3b143878df703f6148c70c8df51f2a20847258713164a3f742b48b851fa625646de8e950dea31bc22f8e60803738d401d80fb170a00bc2218b8306ea006c193833680373c8c5bf8b83090a34dc6d38d231ce23af43878df703f6148c70c8df51e1e3a8c4918ec51f2a392c3898b251fba201c7a68bd10d0215a45c28b871fa62564482866d170236f41ad8b3f03a2046410f8faf1c7a134465c82d11a7e006c28541199fa62e142218d230e1e37dc0fd8da70a4638646fa8d371ce23af47628f951c961c4c5928fdd100e15a411c81190a920c1422f830d0a35087e5c2837508c210cc08f821f182108e65c1848506b63f4c691870f1bee07ec6d385231c3237d469b8e711d7a3b147ca8e4b0e262c947ee88071e463d347cd8bc31e1e3a8c4918bd111361dfc38887050dee3f2c4488fa316e632e207dc0fb0062321a032cb83090a3c3c5548ef91e4637ec5ac8b5f120a3f4c2d88ebd1a461c3c6fb8e4b0e263b443a381fb00ca16cc6fa8cc51d3a382c70985691a6e00c44d08e2b1eee) (ReplayFast.packedGroup 6 0x1a0a173ce9d0ec90b467ce876c83ff101c2d941f983f22e1a057c1ff015d03865b280e0849711a45c3423b976e2e1a115cb6513e10846715841c84133a345c342018cc62e12031c06308a107fe0888fa0832f04446de86f11f42065c5c041f9871601840ccc1df15aa08442ca407b9bee348c3878d370ad204447b78dbd0de23e842d98b8110da06c40fa8e3500f606620fac545122506c65a689128333395c00c89a11b561c9a0cbcd3914de10da0b3cdcf1ba2071425040839f0a020a0accb8308c2158419f8add1d1d04ae6fb8b811a461c3c6de8bd71bfe34dc5d180ae82332e1c3ef8eec82230b9c6d740e5828a318a02dcb83050e0514156805b04f6108c1bb897a8123369c6fb8dbd1702051c22f8091033503864f881591be605744f8409d840207fc1d8402985d20a1c08883ba803700a40ef801a80530274014812a81af1c745a48a67158e27e204ec01b03be2e1406b801b03a62e1c0d8890500522a0c50e801b03c22d043268ac711f22fb404e896f0a1a18cc366861b111e227c1b840d78036074c07081b1170e035c01440e181ca03845bf8f65170103960d880e50052006c0e980d7170d03ce5bf8b81134236f46d48e351d0a3692072c01b03a63c8c78781b11a4615a40708da91a6e2dfc5c089a11c6a36f411a8b83090a382c6cf8c6f0e1e148c7b78cc71f4216cc6fa85b11da23af443687130e8e11f43b280e503623c8c7878d230ad203846d48d3716fe2e044d08e351b7a08d40768f171e562e0c2428e0b1b3e31bc3f184550e1e148c7b78cc71f4216cc6fa89b5124616c47688ebd10da1c4c3a3847d0eca1cd43408f4d009a3e9446180f31f360d6c08c40e59e463c3c0d880ed1e2e3cac5c184850fc611544da89230e6a1a047e980e51e9a013208cc391032e3ed40b340f39f4a230c3fd8fcd06b6065a070c01b03a603840798b8681d7190407540f3920a2abc014887f0bc6006c0f0849f0e162c8c50a820103fe0ec446a82cb149224b41d3896b09d903860d88029170e035c71a8b811b7a03847e980f31e9a3d940d88905155e2e0c2428f231e1e348c3878bd71ede2bc46fa89b5124626842d88ed11d7a382c01485b904121c4c3a3847d0eca21fc1ba8b87003607845d18dd717420d6c3858b2301da08040fc81ff19720ed428783ef1f5e089425c87cb1ace0b62079cb8700522c8c385811d11aa2e0c5578375003608040ff83b3142a3edc18a8633097903865c181b1170200a40708b870232006a070c37500521c2c5c38b23155e03cc2f181b1120a3df4541887f0036078418a83e509da092c74087cf0fa603842f68a8712ca0f520cbc77b1a05046648281e11a9e076c0ee88030f962cfc5638e4510fe1c2c59184ed1d023aa45b541099e46121449140e99b7a2e042b48e2a815f2f2c4d08528805302bc00d802903b607745c2880306a228540e981df170e1044032c3371446111c561866b112a2aa47908064815f36640144065967e2d9425e8ac70e3a149452f88e5106100a6032801b03a6077c5c381dd17be076c5c281b1006202bc00d81df170e01940d8803103a60784554890515a2026400d81df170e16c4691870f1bee392c75e8e350e262e1403281b11da21d1c01881d31c1607740ed8f4d005207ec0f0880313e634dc2b4889d0bf60b9c6ff8e191c2637d46628e9d06b61c942088b3f006a02c41ed8ec501da201c4108bd10d0203a407dc9051552178c6228fb1044903a65bf8da91cc60df47cd8cd1113631bc0cb8fa311863f2c38687110e0a1a2c7e387fb0099026624a845716b22d7c3cc82b1159e02642c040af882202ae34488e515ae2aa448280ab08ae1d6c3cc83330b0102ae40189f302be194c7408ea9199102660818d8a80cb02647e989050036077c5c38e35170236f40d881d31e9a2e140148ac7149e019475e8e351a461c3c6fb81fb170236f45eb8e191bea06c47688cc50052006c0e98e0b1bfe384c5d185691a6e3ecc7bb8ec501da20842d88e4b0e262c9474e8f4d170a3c8c22f8c6f17063c3c65c84850de9026600d81df0b62348c3878df71c963af471a871303f62e046de8bd71c3237d459281b11da2331474e81d31c1637fc70981dd03b63d345c2802913e6200c69b8ba30ad23ecc7bb8ec501da201c4108bd10d02026475e8e351a461c3c6fb81fb170236f45eb8e191bea06c47688cc50052006c0e98e0b1bfe384c5c289f3174615a469b8fb31eee3b1407688210b62392c3898b251d3a201c7a68bd10d02076c0ee880303be3c8c1ad841101560e0c7cd889b006a334463781971f46230c7e5870d0e221c143458fc70ff602ba055cb810a0a3af471a8d230e1e37dc0fd8dbd17ae38646fa81b11da23314014801b03a6382c6ff8e13170a27cc5d185691a6e3ecc7bb8ec501da20842d88e4b0e262c9474e88071e9a2f4434081db03ba200c0af81df1e46117c6378b831e1e32e43f184850ef61fa47d288c31f961c3438887050d163f1c3fd8f9b08b63ac4200848709ae124c26e8413055e0a8c21e8b3907ce07d204ccfaf06b610443bc803519a231bc0cb8e331f961c3438887050d1634d47d2804d9e4602ba01acac7120a2aa44db898506223d22014c01b0052077c08c8b8715e6076c5c28b6517063dac2c48e5f1dc100a600d802903a6078444b4029970606c400d81df170e))))) (q (q (q (ReplayFast.packedGroup 6 0x3447958bbb070e0cfc0114091970a2e0c014804d170e006c0798313041216bc5638909098605547a685691c6a277c09580c71f5e03a47688d230e1e37dc0fd8d37022238646fa8f0f0c6e04240d88f23090a3a0c04f8bd10d022fc47c283ed02420e1c09d8bbb01220e42074c01b01e603a2104c01b01e62e145c1831300622dfc0a280af046903a618c831f18c502be1ba801b01e60c4c563803117e224247ab8208809b01345c1848501e6006c5c2831900520c7c6f48d230e1e37dc0fd85691a6e044470c8f2306262b1c0188ed11e9a242470e8cd51f5e382c46c81051f36091455589df1bce36f40748e3517460adc0d880af1d06027c5e182b917a2042404d845f01e6092e4848ac7098605545558de71b2d091600d80f3170a2b1c0268b831c3a35d418c831f1bd2154c7ba8b4b05e2242411a823b912a219c6b58414846b006c0798b85062600c4108cb7f06320c7c0724105970a154c7ba838b047610541e782be809b2e0c24280290aa62e141c580f300360c6418f8de91a461c3c6fb81fb0ad234dc0888e191e460c4c56380311da22fc47a6890906b601340ff801d1c6a277c6fa81b11e1e083c6de812b1d6a068408981f90c6e3ebc08282e502123e6c39a8f2b17860c12026cb85170612140148553071603cc00d8319063e37a4691870f1bee07ec2b48d37022238647918313158e00c47688bf11e9a24241ad82110b5e277c7878f8518d638d46de812b0a2a37d40d88e830c6e027c71481091b4e2f4406886811e562eec3bd820f03423ebc6ba8e3306d20132108c5530716006c0798313158e00c45f8890916fe0514104801b16fe03cc18980311c51083e5c280130b7e0b741e284148413379c5a1808283ff006c40f801c83f315a469b8be5144e37dc6918cd10a360914108404d861e0bdc1a9804d1f8e0b044cf8e0b130e3e6a0d0c80d173505667528fc08203118442d40ff97062e1c326801b07be23a450e8b85068a0dd465f842307de0eec53b84b5023e092c1ab87e518f1031e0148df71a461c3c0fd8b87103e38d469b8569022238640d88f23090a3c3c75a801b08463e140188ed11bea0d6c31b810917a21a043bc82fb0e221c141878cd31c663e6c5dd82e90ac20fb479580c7173e0342079cb830036079a068c2e50642146a063c019077a1452050cb8716ca2cf41048ac71756379c6308a7b068a1bfc51c88e680c335b45bf4029805201841c0409f8b620b9a04dced11b860d2201dcb49158e23a41eb809b1aae32fc01d40299706006c5c28029084637f204ec9df018e130a014cb83003631b40148e6717022e0c00d809f013a2e140ac83df170e006c6a9844d068a0fbc6a384050b59027e014809d170e2d245c1801b0a2604644cd8c6d16b22d7c59183a90fbe0f7c5638a1d01ae047c5e287030e4629f45468a45185e3ae42838a6109763abc5ce80ea813b006c5c18c6d013a00a400d8ac7143a035c4828f2d185e18cc48e8a00813b2dfc01480879cce2e0471440299706006c5c284231bfa006c5c28b8306ea108c0148c750cda021c5c38cfb013e0274206820f0b29021e00d8b85170631b4014866d120a2b1c1ba8423074a028462d8087140224746a188eb11ca0c542358591026234f477e8b031c4d02865c280291e1e006c5c18c6d0cda31d41758aaf120a348c3878d370ad204447b7886d158e0dd42428f231e9a16e471a8f9b0e1612cc050839b1bea07d475a8bc301a200a463a8e2881a3369c06881eb1cc1034670583e107b619640848bd1057207e47d740a19d362c8c69e8a3c8053006c5c18b8506ea108c079823316fe2b1c2598cdd0052006c5c2837508460e945c38c6d158e0284068878f01fe20140804029970200a2079c233170e348c3878d370ad204447b7886d1b5207fc00d8b8318da38d46fa81f516fe16c45638ed1090a3c8c7a68f9b095e2aa42598ac501e62e1c00d8c6d120a2b1c2e285fb113a0c1c0508123076a20145d883790f1e0682079cb811b7a03cc4d082350612370c78782e706920b945e181091e561cd41d3423396fe2b1c259823281ff05141808eba813f2e1c59f87df05d621fc555870b1646046477b8c0b1582036c1f284ed08d612d42ee809e814322745c38b3f0fbe1c9441682b1158e144c27c8b5f16b20f2467e8e3101423092068cb851c762cfc00d8c6d158e0dd42118b811e9e327c2fd8725076a009644e875b0b820fa407f8fe31c6e034401284a4828f051c13443e9826239e41bb43b5970a006c1d8cc6d08460d4420a89c91446199c3348360874f2eec1c343a5970a0c7c1d143879f360d6c1c3437d9c661df41ad837c87230b9479540a18f8a25f405042e59da20b921c3c89b14b20df617d837b861e29e21bcc6cf1c910ae67cd835b05710dde1bb811e86c317ec5648361116e0a9c62e437787922b8a1b0c8a1113222da182c7791776334c18243498b623f92134c30904d20d245e1877905fe1c4440d830f19a62f441ec83118b6236fa168c48505a10c164cf830f1f8e0d4a17bc30d06220bdc388830519290d4e17b83050e210d2624281b686673a9451942b98ef232020a3c781028e3b1c15c430780d20c1a18ac011002a13fa17ccfa91f120be2188cfcd178d0c3e7e58bc6861b3e947da43099d8e3e52182cfd30b850bfe7e9884085f73f4c3bf42f79fa6) (q (ReplayFast.packedGroup 6 0xdd40748b830ab601445c085c716fe054c0a58dd11b9e072c1498029053b26e4155855f16f60a82149c0511702006c2e38b7f02a62e14014814b0b26217c03d801f02cf2e1c59f87250161052e5c281db03ba200c14e8b8281d32e0c0b3802900a22e042e38b7f02960a4c00d8029170a01445c085c716fe01ec0a9801f170e2d94074429d80523b22074c0e90143200c59f80a0852701445c08aa903722e1400f8b8700362d94014805104632e042e38b7f1ba2015c634840103c2228459f80b101421e343c98e9e82cf04ec28a8b85005233b45c1842706ea014a028cbb50052006c513801902ce2d945c28ec11706021421385a906ea0b6448c83b9087a0edc028855b0abe2bdc478840082cf2e1c13440e98052043a02bcb651841006e0148b83144e0064042825104d22e1c00d81e1167e3ba416c83b7084e2e12029cc7900a63cea00dc251046209445c1808501d2006c5c085c716fe0a1c14e8b85084e22ec5bd805702cd09a600f8b8484a32e0c69d4167888a059a118cb8300362e0424a89091231015e5c1855b043a015c1db401b803608064d08b7f158e241461c4083989a2e1200dcb85003e2e1c041801b167e08c461b890513422dfc51380191706021416c8427076e2ef475f8ee8810708c418e8c371ba2373c0da8bb5144e00645c1842309c6080404184450ab6343a118c029170a007c104cbf516e229d2087c00d002a356a00fc10f003e3662087c01f155200a402dce6d03be2e0445189051979007e014801f00d601b42f8838b00b6028e32f83d512120c74740405b8146016c06ec15f05de2e0202dc01f00b617c4036806b0052028c015c3fb02be00ac5c040a38052016c021ccad18ee2e9a015c6850cd632b473e81550795007e5c1802901d2016c1048b8102be31dc736866b187609a46ae801f11aa125c051802901d22fbc02d8e6d0cd60a240af8c771aba31cc19689091c1a077c73584271876154c1bf8b7710063aac06e864f005601040218d050d7e094409f86930246043c38e893b128a302424c40a396fe08c455c80a30245007e014842706fe007a134c02918f508261048b7f170600a402d80e9048b2ddc63d837f05de200c75585fb18e60f02118c07100e6242418e8ece841300a41778b83005203a40ef828900b60dfc61d84271cd6045c73c85fb06ba0824014881515ae17ec1bf84271cf22de2104c64110322734091871b0c29016e02d8209046208d65c08d991cd908c6104820f83be228c4828e46841334cc1048c03170207e41c5832d01260bbc107809d0fde287c6aa8b82841f0cbc0438b828127024c6c7420981d22dfc3cb811116ee2e0a0ffc42f052507e63ae8741195906865c38b3f1e79065e074802881ff158c17c8e191bea38d46778b7f1b52268407f41819706109c0428145051204542478395024e204401e818082572e142158df0824f03a45c1812713760b844bd402f81d20a245c18085084e0dd42d48acb02560d441e2802e829703a40a3c1db111104ae0ed8c9682230cbc196897b100608b464e40ff9ce60cca06ec289001a3d8c03c864f01b903a65c2831b13b20e0407f89d9170203a4085c75d195903a607f81df13b224145c080e9020319dc72340ff93b22e04080875901fd04065c189d917022b445c3890501fe03a4147875d075e22743ef8c7312ca3fba07fc9d91e9d03ce22780f30eba31a2079cad1089e3d7425940e993b23842068c35b061d031e0f088610b2502be4848350814317fc61b8918813b32b41c98aec8123393c0264087970e3a2404281df1cfd01ee0f088650ced013679184851b4500c61ed8f7102b100a600d8fe7004703cc484801b170a0c4c0188ac7004600a40268061970e02844d6827d16fe3bf426181550455013600d80f3170a0c4c4848ac7006200a401dc319063e37a401d8de71556018201dc09d00c100a600d80f3170a0c4c0118031121201345c28b8306fe154c079801b06320c7c6f4831312122b1c0118eb90be22d2401d802915862b546ab4029807600a46fb801b01e62e1418980231cce34dc6918569032e36f45d1870f03f6044470c8b830aa62fc46358f850a2a28cc7878319063e37a44848ac71d7217c403d8f4d06b638d40438e1d19aa04140958da71f5e35d4705845f1f362e3c0a3404d970e028407f89ad03a21c8c3f88b7f1d0a05141438e690b3100ee00d80f3170a0c4c01183df121200ec2d2823116ca2eac085403b970a2e0c1bf855301e6006c18c831f1bd20c4c4848ac700463ae42f88a1d07be23a40188bf1010e2dfc10781d11dfa2bdc0d08345160a2d64226803b1e6602ec35d834f1d4d008e00d80f3170a0c4c018890900460134011805b9ca2006a026cb8701c23bf400e801b01e60c4c0188b8701c2242477e8b7f17062b1c54e814b168602bc16c805a80472e0c242804d170e348c38780291bee07ec2b48d3702223864791801b01e62e141898ac700623b4418f8f4d1212008c0ff801d1c6a277c6fa81b11b7a04ac78781f91d06027c31b82e502121cd4795868117760df41c38faf067e0402011cb83090a01345c38d230e1e00a46fb81fb0ad234dc0888e191e46006c0798b8506262b1c0188ed106323d3448482090b5e277c2618e3502563c3c0aa8df50362031c741809f0c6e3ebc0848bd10d0203a46d380910032) (ReplayFast.packedGroup 6 0x351412182071a610f066ac856f077f090c69683bd9a1a09260c98d128487064c0e68d188327090c2aa8193032e3392103c207039b092428e819703990eee76f8ef31dea3f5a192c1230276048217ec2fd064a0b5a1dcc71b0f510ede4658930876b282c5028b92876703dc09143a9885a18d435243a797021e9c1ca80a702450e6e5218c4f14890e6607980070d810e565c0835501861e9a1c8cb81113a1c7c1aa4369970e2c2462f8b0e82f32dfc0a984e702f10d961cc8b8483af2c84588407583ae01d21b1c4db09ca2e421a9c6e50dce2e4a1a4ca6714c6298453281230dbe1b845c9433393fa280c091431b9552242c54b42ed8e7e0bb207fc09101fe047a160c0f305810c1e5998b3b06690c165868c4916210be629f8be10a690bde3628c1b0d8d0b8641a882e85ab1c1c09142d396920d8a168c89d06c90b2e3fc87f7023d0316062811e858b1d1454f42c181f2048a15fc8d1164228fa155c539170d0a8659e8b868527279414940f181e2270c149c9e902450a165c087ad18661e9a134c8cf14ca2902133c98d1322047a128c535058903c64df80f1138507ee4cc8b85088e103a0fbcb810f5a307c3d541d58e361eaa0d6c6db0dba2e4a0cbccdf19c218ea005cb6d00150606514800a800722e400141399166000a08dc8ad001503fe377800281fb1bb400140078cc2001a079c657000d03163108002815f187400140918c2e000a042c60b000d020e304800680c7173c00140538b9a000a004c0090b46002a026c0090b42002a018c0090b3e002a017c59b001100a6229800880030b54000402385a60002002c1390009008607e8000803f001401080068037006c011801f03022e02011c02900462fba00fc02900460a24017801f01222e02017c02300522e0c0e98c2103aa0af2011cb85003600a40118b7f02a600c402980ff01e607dc026897b0235008e014802f004601360ea8b8280472e0c0148197068a008c2fd8b8102be00c407f805301e607dc6ad886b05562164434897b14e62ae42fb8c1d0be2109c1ba85e306a202bc48b8085018a0134383864f0c8e28f41a980631005008e014808303ee065c1a2805301fe07ec5c0815f00622e0c21381d518e602bc6ad84ad01e6008c0d641fb8e8a1c94041834501fe2b5c63a803902be1ec43da8031024f02c4482879a8107014c041832703ee049c2454031805207840188c2083ef00a41978d9c832f00a41b441278052004e009801703b60cfa029cb851706006c0148c37057e07544bd8053123102163a68031157203fc2408603122e0a8438085f1118e0f8a029c02905120d140cb8085084e03fc26284d31842046c018812703023ba40298b8118d62d9c759867283ab00a40d8cb850022005c196884e835b09a41608b86830309a411c412784d2068208dc269063503fe134831481e709a42f2408384d22dc2031c26905ed01361348062806309a4185402385c209a200fc1d3157e03ca00dc01f16fe3a540488dbd003e369c1338b7f04d20be400d87b91702065c6fb8aab01fe382c46c8e35066638646fa8b4d00462e0c0428f0f02c22e147a6842702360b6416e831b151a0c1c75f8401021e0a140ed8d3711420abc73980310e7a04ac75e85b11d4612141ba80830b5206dc768804d135236fc1ec8bd10d020df41c38ad90ac2123c565848911aa07fc20181ad07ce25cc29384fd1f5d046e00f8b7f155614b207fc1d301e7008c53a4091803e2dfc555847a803f2e1400f83911bf609440118b831e1224645c288bb17e63b445118909032e37dc1448e3505ba0b6455480f3170236f41748e85135a382c75e811b052623642f1809113520f6c4db89850ad612f434383d6812309446fd82d905ba3c2471a8f4d00460a245c188bb032e2e142138919121202145f98ed107222aa451180f317020ba474281451d7e26b463b811b1b7a0a4c6fb8e0b11b2013469b80ff1d7a33147c481fb10da1c4c5928f0f136a16c41688dbf07b22f443408181070d013675e85b11e1e2e0c0488ebd0b623c3c46a83b303ee387c1ed89a91b7e0132048c4030596040c4b78449060a0f6c048411b9bf609440118b831e1224645c2828905b20b7448488bb14462fcc1c880f317020ba44d68ebd032e3a140a28c771d7e36f45548df71a6e3e240fd85b11da2109c00d8f4d1c6a3c3c6d481d51c3206c46fa8e7302b226d474189a91b7e0f645e8811b170602142138127022a123c1a4411b85a21a041c3804d970601341828103078e046c20140f380460a245688f8b072a007c0798b86872b24fc3ae81031cb2031c18a88868723008c1b4c40b17050d4e00a8f62857f0afc5c2405399da014a017c02f17090d261448bf6868b227447d8c76867f2bb461043339b7a065c6fb856281ff03fc5c3431b80ae2e1a18acb3f170d0c1e1158b86860b3a9c5c342f98b5e2e1a17bc937170d018e0318b8685d32b7c5c342e196b62e1a16ecb59170d0b665af8b8685571904155882a858322543f78b3f077e220c16742bf865e2462155c0b91a090a8647f89168527006c17c87b91a6e099c028cf651b4d006e0288b81003600a44aa8b8301d32e142d48905059a250200dcb85003e2e1c01480511702171c5bf801b1ba203a45b2814b00a22e0407481b88297015c2008c6903c2228459f80b10f1a3e2a074cb851706))) (q (q (ReplayFast.packedGroup 6 0xe9e1d381228b37233c24b45998792071a2c5c6350d9a1a9a2becb210af916165c385511759160e1d086508afb2e1c2e98c470bb115de69b81719a1a05c22b9cb850712275222bc84708ad15be5a887768487090c6ee456d839e377a162cac9058915ae144897b04f110c64818430882f2e142218313082d12e625c8b868ac712ec5c34561970e2c84585455f83d20e34332455d880a2bbc24844a9895237422aac23f0de5153e4688aa9125114fe5c383a10a6d14f65908b868a732e1c4c78b3d097114d65c3898f164e1f7c516452f931e2e1a26dc5f509b50f163da83c48a5b2344452452984ca09bc5df45258d4a305435345238b022a5208ec70b023910b658e842c8a3f1c1c51f41d9970e15dc0ec853c8a3b2cf40eb451b822600ca0e3c5f90e8617542c341c38386071c5c845199e8a3f2c7ac8fb9165a2e2228bc6350245144e5208c2d148d143e3f78a508a1b280c40c850b826e0fe409040c5914220b2029c05301be0312283c931010a03d409144ff96fe045427ec03f16ad139609e8122892f125c4e0428d8b7a29b47c68ef51e0e3bbc146423f8a4208fa111c52112a2065c1118eda86e714840cb83731c7d090e2908242842714841094185832e14840c241cf8a42073a1e7c19712a214841e78f2684d714844a8819704d50f9e0cb852112a20f9a1f1c521032e0f8a1b7c521032e0dba15ac1970a42254415a8f0087c3065c29083e089c7065c29083731c7109be290819704dd0996290819704c9096e290819704b505c6290819702e10c962908197064a385226ec16f0e5d136e334875b0b0d135e5508aa7172510c6472843089a3270462589c2897b26544cb811e89772cfc25ccb210bfd0f065bf83c115c9072677281c91dcd05360a6859285530aa413c40d9832e148413280d904de2a92123c07f048e0882254cdcf13421f445bf44a5904e3104412425f906e1904414423d919228fa0b7c52104be08f46dd8a6f094a05ba11ec24302dd065e0cb85e70479129610981ce89430ab44af449f822a172220dc43d08350bce32084ad104a17dc179443388662e02044c03d0065020604480810d7d126636686410d91125e61189c681ef2b1c59f88df14ba03dc4b3449597022b442fd858101c5034e59f8ac70e3a034c52d4493925e24c42f38ab10b91123e2298aa9081e274a1afcb3b06bd0b1655782c489132ac449544878db21b5c5c941f797021ec438c81f688a30b34228428d9e0a3c74797828c889b113449840d381a620b2240c8c10c5511ee05980ad0d8108de0c4885c832715743114171832605c411b43ff9e6e0ffc79c40a5814a120a235c8490245119e470812288c3373c3e38dd0819f2e0438c8631019e20ba22fcb810e3220b40678630883b25c420e4459855a09da22bc0b9107e0cd40ab8b9288ab0cd40ab43339e6e0ccc79c435f959a0d7a05bc9c7016e26fa229c8d115521042218c8c50c5502ee05d882a851b0a343fe87731eb21dd4297843088a3048c0c788cb089b3064497444b91a2147a21fc123052623744f04437855a2482124c60301060922219cac90b1910c63bc8f9711ee10b67d388fc883b178455784159256312c4964411947e0334523440f95521036468808592520214498440791a22cbc4df43fb941a178c31c887f0d410ea621586cd0751025632780950d7d05960b1816504590fce5c3857902e50fbe3ab8753023d0e9e2ee83ca8607111c20d40e392ba258407183a6800f001c05d814285fb0b5c17e830312b901d61c6807487db18d436686a485c31c74170439588ca0e520f7c02d024107b60f781ed02250fa65bf84f1022a05d60ba8bd50b9101d604b807900e90f9e1118ed487c70c94707426f84de37aa0c2c1851b8d0f860c28dc087b31ba437183cf8d6e1acc15ac67d04d716d4111c223056a09ac34e83738d360dbe34c83258d221a3c137c26f04cb09940c2c25b030907261b9897912fe0dbc19241c18f7e07040e4419383261caa11bc193046d096e0c9825a85233efc7e8428d9e6a3d2a136cf0b1e3d05be0b78de284bf05bc6f041938e52064c68a41cf839e372a121c1cf1b9105be0e7816f1b99084e1098db0839f097c2b9829104da073c1218d7884bf084c6da423f842636ca0cbcca5032d08f66518196842708f414681cf04bd065e11f8519032e084a128cb870aea09421dccb810f620ee21a9cb85071e374a17ec13505f901d6098807483af075c5c3434994c2298c1a9834882af055c4fb8a2e86bf05b41af42ed85da2e021e5c6a318461aa20a1c143115d0f163d48b8087831e245bf43bd827e240216bc13505ad09860ab8458828304f40a0417582ea2dfa0bdc17b16fd09263c38b7e809301242f48b7e839f09842b681cf077a073c68682491a52344411f8519032e17421decd231a4e0ef21dfcb87167e1fbc1b443b788620caa1cac46702250be60b6859c83ab2e043d881d484c72e0414283950f6a048a12cc9f713fe2e4a103cac91536316454a41cf877e35020cbc19719c5073679b89eb1e7107263e381c9024604fc09041958c9e025c412418f859a0edc0914177921a176c494417385f22e1a011cb7f022e0a5c0bb40218042008c089416f831e160c0b98195048635ec0e7816f1a1a07342c2416f84b205c4103816e831f36e46db818f0afa090e13183c1077e) (ReplayFast.packedGroup 6 0x6445bf85e3158e2cfc6b184c9170a03241988635014a064412480a50cd206441ab80ff0c2d0926069890502462dfc555861704921c0425a41c7814a06442658ac716fe2e043a2866b0cd2098c13988a10bf60bb425a80f7897a10c2064c39f17fa0caa052ca0d170a06445bf80c910ea029426384c10992132c56381c705fa30dc4cb8995058e074c0fd860508020cdc4508a23072228440698d61120a03da17ec1c7058e077c2b142c783222dfc064829b10ea132c13a41c783222dfc06488750536132c0f082748193029406482c703222dfc17e8905038e12f43a2872108fd0bf605280c9058e06445bf8745158e2c045ba40c9874e02940c88b7f058e1d1426585f516ca2a3c53f8c2105fa16f406482cd0246232c2dd45f583222dfc1638745158e2dd207fca81121e244407f86028b470b2c573426383c2074c168864104c50f2e2ee86cf0795098e59f889d0e4a276c131448191b61202181c38b08560c0a163c0a517022e1426084c70992132c5088ac7058e07842d183a7186e265c4ca81d3066e31dc30545a3967e168a1d3c1e1014a077c25d42c79702029426482c703f602941638995132e30dc0c884c1098e13242658a11158e0e9c59f8401066e228424aca231abe19821d3cb7f0b2e2d946b442c7814a06445bf84c1098e13242658a11158e0b1c59f80a4858f0b1c24a8d571abe358c3678c21092a0e9a2d1c1e113e62d940ef83688b331fc46bb40c996fe178c55780c887832f3c13f426383aa2e0409185ef04c50b1e5b288131642243c48885a2814b2834052829b099606445bf8875170e077c13d88a1170a308460a84c7158e162c5d68585071610142a68547155617640178b810e8a1c944e68630805f00bc0c88b7f099213ec1518d0f11a2241445242b580b21662053c38b058d02965c381df03222dfc563864b141a2e1c2638b85071619442ba8b4b03222dfc5558bad0a8e15342648ac7014a2b1c2638585170e2e141c586510aea2d2c6af819116fe2aac5d684050bb218d424a85e3056902966ab85dd014a13242658a930e9e103c29485f4814b092405283c10e0218bc05383c912920cda325cb810c7f1d14607452985460a0413d449594ea16f2241c7ed0c9502960528b7e81872dfc533870718aa030c0fe40a58bba029435542fd96fe1ed42ee848283232e1426384c10992132c563863f1ae6197461b8997132a07ec3028337144614a40c8863f099635cc32e84c90c0a14a465d41918722284459f8369151e29fc2008ca911420644179863b1aae318c2f882fc8723288c5c085810bf622741d583910c820f2424a4529899230dc19b8a2303f626544cb8b65077e2254335805518a60a6c61b84c7098213242658ac715fa077c13f852914220a9c06986619ac63582294cb81092a17ec294465d8c7e132c6b9865d1976158a32ecb210cb72d94287463f970e32ec3358b870c7e32ea32bc5910ca1194e20788aa8c7f2e1c1c5863e8c97192c25f4649859a24ca31fc63f03be2e1a31fc4c70ca22e1c2648ac70aea2d2c6af8d63066e22546b5434386861952195ca15065518f646487fe880f18e4203463b93c600cc2f3862d941a2344494462b94422864204462983a62afa313c3ff02420fe679b83f91e71188e50682cd089518860368a248a173cdc79c83ff0a160cca30ec62f0cb9186e46889be8bb3233c2ec46179192239431546158b3603c2309c7bf0f8e048a306c38b02e5182e4828a2301a62cfc304c2f31435181661b89d48beb13ec2848d0e8a532e042648ac715260cdc699889d07220eac32383c887cf0f9c69542e18c8e0b820cbc7e9032e14862428f0c89c717e442a426d98fa33a4136429199d20a421ecccdb1a1a14a20cbcc7d1a1a336c5fd867f12a2065c29083d91ea10a3663e8ce90519036666d8d0d01b1088e66d8d0d17f6088a1b9cd0d19b60dca0c2cd0d03090f3e63e8d0d19b62fec1e743e79a1a336c1f343e39a1a336c1f1436f9a1a336c1b743e19a1a0f8226ecd0d19b6138a137cd0d19b609ba132cd0d04c90c9666d8d0d064905be66d84dc811f336c0b78d2080ef023c03b8610852b0a540d2817c880f283420342b58cd60f94355426b99b631f4686826b0fc22ebc15a404f809e08822f5c5751696310a2f4c1df0b0917965c2842b074517665328a468a27299428945d586ca0cda2e8cd0d1a6e15a4132425b9a1a096a2e7ce011c26381a2e6caa9148d172e231858484b715a412d45c986560cdc5078c37138d170e0af88508a971d7c3064523822e045451f44e588420caa17ac3f913fa0bd2135cbfb04d50f9e5fd83e6856b2fec15a42f589ca048216bc2f505ad0e561ca84df09a90a467d7854b1f720a4437d8cb0885b2274392864109490ebe568852284ef178c5bf426d9d8a3b7c1dd873b1e0e09b478d87651e5e2f0c7a2877917a210b437d40c584ee0ebc062445f859a063c2f08414878b2e042f983c4819f033c614845e8b83153431145bf8aee1baa28bc29b1cd103c628b80f08b3727942cd45bd8b1630541f645bb8bc62abc49945b7919627d44e2456d966a20e441441cf8ada31fc0e78ddc8b6b1c2c2d7c8d1147d16b653388190c6a03c22d5c28702a6172a2d2cb7f00920a5c0bf45a385962c4a25fc62f097d168648483a28b3f057c13f459d9e823d0c0e68f230fc5)) (q (ReplayFast.packedGroup 6 0x1a9403185050c1637e45bf8145151a29f42fa81c881fb16bc4688aa901fa1a6425e41c9932a317c22985af11a2283407e84bd096a022c2c5864883131a9403185051bf21a940318b7f170a05145468a7d03122dfc08a82870602131c631418991a22dfc0a28287141a24a42f3885d0311018e5c3860b132a3ffc3528e0b046e07242dd8063005e1cb20e4c35b1f363ebc5bf89a11b52084c4ca89970b0236f46e28dd9039e381470b898b011e1cc471a8df50a8a263c7918f4d15222a3453e8fd30aee186c2e78da117f2087471a8b7f134236a41098dc51bb2073c7028e17131637d45fc814513e234dc2fa8d23097615a422e8ec70776023c39885451dbe1cec3a8835b167e3ebc6af8f9b1e463d345bf82bf051a045c6368dad1e1a072210ecebd057e234407e84bd011624a44d589a3043907260d181c8846f2e1c59f8b7f050e182c4ca86a5028a10dc5bf8b870d4a182c4ca89970b0236f47ff8b5f16b22a445468a7d1fa615dc30d82370d4a2dfc0a281151b5a06260c48400846f38d45bf89a11b52084c6e28dd91c16073c7028e17131637d42e78da117f23af476283bb011e1cc42a28edf0e761d440a289f11a6e04544ca8c37132e263c7a688d10522234459f8e3516fe26847058da90b7208dc25d8a0d0d3233441e742919bee1e943378f4d16fe051471a835912be0a440c48cd10b4a38844c28801125919be6918569141a1a6430983ce886f0da42dd81e100c609ec0c486ab086e1a7222eccd10b72184a1e7c44b1b0224f414842378fbe2dfc0a2859312be228411b89d1135e19e20cbc3cf032d0aae5c3845d0aea0aaa1f1c61307c63a5a148cf231d7a0a4469f866f0edd1aae5bf84e10d390a4675e8d3f1b1a390c1958f2f0ffa0a4234ecb7f050e1a72354c8d112651a96352802f1b311a963528b8115b6303a352c6a517021d7436546a58c162e1c4ca89970b022e0234ec11502f91a6e4c28ae103810c0e18e830288832e1421084410c3d1a6650685d70709105e2158416893f08b45c54297852e127a305c02f0c15106e210841a874f2cfc1d38d568a0f02dc28389c68bf32acc5308a4687df0fbc5c0434982620e821a1c343069116362028b2117590fbe1f7811f0bf2224c2c646979192239a1b3c17316960d9a349c405164214da348c62f137d02063268a1d0102364a265c4cb0c21129e253849d0ca11a3e0b886ea8d070e2c34146898fd61bf438a854a8d0715d4328466f9c863cba0ecc45d0aa20762309cdf709bb0dbc6688cf309b903c6037806901e1120e3378482838307046e745c99b9e184c6e845b7940a16da121c2431a39073e0e78d1c8827104c2e445a396ca168a2c1c583170d08be1178b84895712ac5c340a5814a2e1231ec98d0c790ad602f82b4852b0a545bf44f389ce2ac44688384853313cc14c45cf8b9e33c210cc1e500f2086205ecc55017a0e6a29dc5510a6d0d261a488190c6a339a26ec4dd0a750d0e43c886f08110d061a0834286ff281c26b4373852620643418122845f0dfc117427186e609c22d7caa90b5d1a1e4978c59124d1a162a889888323330c0c8811e85232f44148468391c2233c1de467f9692193444e867d8e4a12920bdc17d174a05ea33cc049082919ce7788d1e86b30d64290466387ca12d435345778aee096c2508d228cc3193c1d5465d8b022a62329cb2f0ca512fe25f811e84bb2d2c59f864a846f2dfc0a2825d046d192e5c3838b180918c641d839a8c3736a45bf8b811b7a26846f6460b8c163662306caa9120a379a305cac716fe182c66e84b287fb2e1c22e85e887eb3cdc79c83f507fa2e42305cb7f050e09d40ef81e10ac50a3676885b1051917a62f48b868c072e1c2ba860c898f2dfc27884c68beb2e142158c211be10a6621482988afb15f45c345c18a8e1502272c4e50a7507060e08dd08b772e1c59f835706d116760d688188a4327545c240478092011c49444cb844e08820e1cf371e72189c1fe83f5038509b6554872d187e2a6210ecf391e1a09b20e4cf230392142c77987651a2e2f0c78d87791e5e132a10dc21b1792087228ccab107350a463408bb905210bd679b8f3907fe280c17a44ff9642186a27ec8d10b9913967058d231a6e12ec2b484dd0f790a3676c828c8997146469744c996fe0a1c27f44c789fa2dfa260cd251c02384a25dcd231a6e15a41f144ab8ace151c24842998532170221bcab115390e9e4688b21016d0e465b2881281f303e44e3432b9e323cac2ce85211e8109264688aa904910bf659788aa85db2c9c64242c791a22aa45978a3e84c710bc5c842498e1229220c8c8c511cd03de3ed87dd023d029621e84e4805f029433584cb01ee2e1c263840103be09d41458bad0a8e228407b8b87014a06445bf84c90cce19a45c2843b071603245118443005e2e042fd8745095503de0c88b7f158e03dc2828b810e8a09245b28b74849302942658401032203dc4508b7f0a0a19a43338b810bf62b1c17684b5038f12f407fc3c90c2d03de05284c909962b1c0e380f703c2077c0e98b3f06d22d944f98401170a228433384bb186e2654305833681ef02940c88b7f0cce19a407f874b0b2e03da07fc1c7014a19ac4e784cb04e622845c284370cd2199c2648ac701fe30dc4ca833706ae182a07fc1c7014a19ac4e785950536132c13988a114ea) (ReplayFast.packedGroup 6 0x143e6ea8a6f07dd0fde59084090a1d0fc640483f107ee31c22c2c6831ba91556449882482e305c46ec8d1b17ba1a3a279c1bf1b8a346c7ad8da90d1d13be13f8f7882df05bc7c7444d889a2e1a269c3050cc906160df8184819b033470144cd819a3812047c0cd011d073e0e78e02898b073c702447f839e023a06cc0d90f450fbe06c87a484ff0364700425b84b6155211fc25b047d05c60b8855484e31fb43f583ee84df09bc13841b389be06ca0f9c1f304fd0f661c583d888af172c5c34447888e0eaa20bc57909990b4e1698b8487eb265c2eb41c3931a1a5a0dfc171047d06f60e181bd037e0fd2204c409132a265c5818830881310245818dfa8813102465d41758a4605d2204c40916fe1d2c5838b7f081211fc3918408806f115c01b4409932e0f244ca8b7f160613ba1e2c5670b810d0e5c08ad707890b0620b8b8484ef1ae435a895c816b1694279817a815b02b405a882a83672ac427082770709050e5c08ad707dd029e32b8b86800f2a3c18e832d065e134c05384cf065e0cb45b28b871bd2163400340a792f609d414385f4800f0c744688a7f151e100c196832f16ca2e1c6f484cf0c1a2d745b1831d11a213142698a7f12e225b42c280a7147e291c20888190812040c4458699123606cc204881911a2214c43183430092008c3b88007028626f20d9c1b3058202b44de469994fe2a3c316467388da1502337cdef0ce62ebc3e0466396fe0a1c0bc42ab970e154415545d78fe618722a5c31d09a913be5578ac709dd146651586a6855b1c943d740fd855a03f2152caf7195d0a0e152828289ef13dc2808b908a1b1fac2a541379e6e3ce41ff86270a1a04dc28c447390de21e45c9444d8cde11321f6c5d70cc5087650688d107da0874208812284a3005c0088b8708e60942341c25b0dd519f64398639165e2df233cc1ab0f5d19d65c28be88cdf07843f7827a83db074c1448278814f2e1c0f680a688a72c842294665970e0e2c32887250c7b2d2c31e46459b9e37443e187c9172518f65648a5a8c1701a430546218a3a048a28ccb7f07fe0fe417a8809008a2ea430781170a31180643c8b5b0c01182e035862086df36f45c08b7f1b520dba02ac0551e6517e62e38b7e8beb11745bf45e983561f345bf41fd9b5a069c5bf41bb8c1631c45c881bb03f917963698a170d891646385878a86df26841b745778792323a29dc4df005e1352299c8090d3914c6221841888f7175c2a74399873211ec4de417596fe0a1c0ba43fb87f621fc31c8c2b0aed14ae32289e913c1147e56383c9153113365a5867c85a70cb47af40cf97020b4c3228b490e4a033c4a581231032238452f44cb970e26542b0449f863a3ac2249cb85063a179223acb8708da0cb419785910609113659f85ec87b330dc2b14359949a3eba168c90f0c790a4650685e315721aa2123cb8708c617a2121c287180106be5c3819588da180a0c0c56706b1046e0e98289048d036606c83d916fd02e629d8b86812b2e1423184790a6614c405c80950236242440181311046047c0d78b7f0cee0b2c1488af900f2065208dc0b9120a090a04ac11b025e0e8405c84790a5614cc2988463120e090c266831d167e17d404a411b825e01e41d040b988f2118c29585330a622c1c57e8a73017204bc1d08079012902e64ca89971606118c29984bd035e2dfc4188676812b234459085f90c22199423a864f05a22e0422685f70cca1844327890711a219dc44a86751056025436483d51442060408d80b9010a2adc4928b931096086a226cb7f0e9a29d20cac6110e4622540ca424388c614cc298824316fe19dc14885310a66118c1218b7f16ca19da148cb210a1d090e4688b211572147c14883a2819b090c6e781cf04262f6a042c08501990a46215829083d307a42654325889a124a137c26f064910d6137843488eb003424f4249965e092214dc875053504a623a8128860b1a0c5c340f180e203c214fc305170d064e14f81928863265421841d983b22e1a241c99109050206040811e8c9333446c6417582ea2dfa321c35714a118a65948b2b1725186e55582d48c1b2e1c6f488a685370a6c314460b834a06d40fe40fd851203f22fac7ef19590f7647588e907b910d61928da082fb045c385817c832710d40c9428f85360a3c350455995622abc0be424f8ab2093a192c25b047e37146ec8e01064a39341b745cf91a22ae40d783850bb612f22dac0ad01e61342148ca0f084e141a0c7c819052217c436140cd947e291c066818e8b3b287432189e082f705ec5bf458b8c6a15da277c597153d0a5e14b8b7e832713bc0c942a98512074c1544143816602d40a1436f84b608fc6e28dd90dd634947048df704e30dbc13887ba8aef28342f1869e8323099c0c8452d919e144a28ecaab073512ee4d287d502450e6e3838a6707351176506852c879f2cbc1e744379192047216ac819148a176416a43cf957216d21ddca0d0bc60e120d7cab90e020afa0a0c1af0281094e5c3898f0a39093e10b8253049e04821acc57117210a465308a630b39056e5978e7a8253056c0f181291afd0a3661b8520846f299c065839a80c700bc563860d00c508762ef86cf0d45020644a8080839322546b04189880a124207ec97b0b3d018e031802f0965018e5bf86a5028a365c5c3860b18be062407e8b870312)))) (q (q (ReplayFast.packedGroup 6 0x27cc4018d3707c215a42878f771d8a03b4403882117a21a040ba8ebd1c6a348c11f8df7039e2e046de857b1c3237d40b58ed1198a04a404281d31c1637fc7098b8513e60f842b48d370a1e3ddc76280ed104216c43528713164a3a744038f4d17a21a040ed81dd1006077c79181e106b60f6424089a107063e6c44d803519a231bc1958fa311863f2c38687110e0a1a2c7e387fb032e36a419141759f5e0d6c1ec8779006a3344637832b1c663f2c38687110e0a1a2c69a8fa31f362834468845d0c5a2c840d98b7f0bce05d20b5c085170a110c0ed81dd130607841ec8336825302140ef8b87131e2c847654085810a36641e64085879a02145c38129141a2c8446885f5141a2e1c20787ef16ca112c265836912de25b4183858916762ccc239888b18a104a60b583cd158604a45c28375010a087a094c12902d70f34201816a825304a41e68085047104a65c08085170e2c8450683cd158604a41dd440f96362adc300429f970e2cf4590898f053d100e1e6808500f90f362408615190d0e9e1d38517073909fe13f84bc8767165c74a43a78c66194a18bc4170c950aee2cc811e83b307647cd42578ec2243454b4189941a2344554840f0766100a042caa903122e1412b848111a228341c08905071615d46b68c99158602142028b210921062648282bb141a103c4688b8507162b1c12b8d9915520e9c22b83171586355c0428b4b03110aee5c2838b158e241412b8d99155213fc57f88a71696133c17883cd04ae2e1415d84ff958e35d412b8b650cd6199459f883105e23b7418bc25709020c5a235c84508d511ee20484fe874f10241d3427f998611ea12bc48104ae12046cb40279b5209fc6fb802706dd12065bf832287df369c6fb858507de27cc69b44659bee369c70583ef16fe3dcc3094241823e0f2424042039a4634dc1f0850e80cf019c2eb40978abe025c101824085bf19ac43a83ca85930b7c232853a84cb1c8c4fc41f1821a076c30c41e59a460992094c1e5170a04a411541e5903e2dfa094c45b0aa204a41c582c903ca07c2132c56904b505fe143814502fd01760a2831300ba278a12dcdf71b4e096c6ff8b7f01b209942a140a9970a02a467b43119e560c42352c1cf05f106462e281908b0b36ec2c28b8084d7348c69b826a87c3348c1f045cb9bee0ffc1fc863f0b950d0e5bf84f1068518fe4db8be50a150a4616682908c2b0e0434d8b8115ae2e1c5c0861516fe18fa30acb811b2e1d7460745f3819218522c2cb7f1b4e171c2c2434383b6077418084c902250ce65c085f30e4a0d0c19c875d17a50ce65c08ad70e4a0ce20f1c44503c51a6e1fa848f97022b4464f83c91e9e1d6c2c084bd0c2d0eee482848e8647234455c83ba84d715a413542ed9f4a230a013c32305da009c52b80d88d333b441f346538d9a339a328cb85063a08ba306c10301890c8e7058e1305db0f6c34d8fc285c708fc3064249811a09241718e84849309245c28322849319445c387df05c602341248ac7120a2c9c6a38b85186e257c19b88a105d9103678689b4849319445c387df011a0b8c5c2895f114220745638b3f121209240468653170909265f68b271a8e30dc1ea8aa9081a234c45a82488cfb2c9c3ef8b3f0d3113d62cb84f485c70b8c5c243298b2e2dd2171c2e3064719445c38b27011a351c302832906461a92171c08d19f20b8c33e8b7f083a24143288b87011a33e43ef8ac712e91a964bd8a748cfb10ac04683510ca726b453a42ad958e17ec2c0889d055919460468e6c85db3aa47f7418f94c62984176818e835b06b4091457b9662096a176c64105d914167e5868a883b241420e450189f63ac21b6cc7106d906160b88a6f0309127e50783a288ff3cbc3b743cf9e5e3d1a1dfc47f0e650be623f8730811f023c39841e38a020be206cc27f01b1053e0f1814e84ff096c13f43219b520c82136c45b0a0a127a0f8c4e110062f020c2c1851bb1067e40c86a5024502361368d9104da2cfc0468d9919fe07c40cf426d9b3207c45c38463079e36640f88b8719fe067e5bf826d033d07c60f8857b079d07c61df8b851b322dfc3358b87071622540f8854b158e35d433e41f1920a36645c38cff170a0e2c5b788951ef61f64136857b03e219445a58939135e0b3c1ea86528cfb2e142d38d6b0cf915ee1df82471b310be62bd82f8893f137c24f43bf96ca0efa1b6c36d0a4d039e36680e68c632cbc2ec88190c610f9e2d883e68d4f2414647432b86562ee22a5c50508da10e60a4854a85db121c362426d970a27742ba838b120a0bb40ef864b08722b54202826d149a13f2352c8cd1491009e69c80268d4719bc78b45c19b8a1702350c313194d056e468815a8baf2b1c2eb43bf85da0efa290c9830a410bb65b2840905d90fde1fb83be8d330da42048b12839b07347918f2a8d2f23947814691880a2b52339c15f1421152676385488ccb3e4420445658aca151c33944ff941a13fa32bcb7f0292139c40b454b89ce152a195cf230655183612d8fd889e736ec27945f5932e1a422b0c66b0b790e26450889904e502a61c68389015207842b08ea08baf0f2461c456187160e3e5c3822b96ca0efa054c38d07122bdc1c58b87071e15841154091812202a42aa425b84b6376468d8bdd0d05172e66885151ba90f8669b856907c117066ec8a6f02e1) (q (ReplayFast.packedGroup 6 0x2ae4918bd10571000e0018b8101562dfc29a8e28815702ac1fd40d19c6a348c11f82e3098a2e1471d8af11bea382c01a8b871ca215a469b838b1e9a077c1fe864b1f5e169c2ca843d07860a0414581811e6e16c45da83e301a1037e5c38d9681b70bac28e8b2f086e12d407b83cb04dd02ae5c2803501b62e1c5938d4701560c4c30240ab81b62e1c055867d006a2c9c6a38c371c5e0fac5c2800301da2e045bf89a11a4636f4171823f098a36a434182a505f238d46fa85450b72382c26083db0e7a3c8c7a68f0d0cb20b941538f2b079e2f4434080df070e0d6c3bd82fb0e221c141878e331f5e03d61a1828715bd037e01a8bbb003a142a06dcb85006a1a842378d231e1a000c5c08dbd1e9a02ac70580351ca23c8c5c280ed1c6a16e41718b7f134236a434184c107b60b9479580df09e203d411f84c5054a0be46fa85450e7a196415383cf17a21a041ad877b05fe1c4440d830f1c66036a07acb7f028a2eec1ff83f90a65037e7918f0d00062e045bf89a11a4636f4171823f098a36a434182a505f238d46fa85450b7202ac70584c107b61cf432c82a71e9a2e1401a8e5101da0b9479583cf17a21a0415c80db83323eba055c00317023a145bf40838c8a27fc2e440738fc611a2037c9230ef22f4417d8cd306f5000e0018b8709f2101c2e284bc80a719e41aa400383d6014c00182eb0e8a2b2459789df1556047409c80ab0c6212d42de89b301d5014e0f5889d00a6020c1b08365081201bc06d85fb113a014c01a806f16fe13c43928ac906aa1ebc0d581450d39000e1758b85071601cc204800308122e1444e8647062d000e06f82b5023e000c2f581df0c9501ce5c283a707160bac44e87250c7200d469e80df056a03d403983eb0772311435e86af06ee1494507821c81eb34f417583cb02460ad412040df970a00d433485a71446110c1bb40db970a00d43ad87550b02000c2f5864b0b4e23bc511837680df01bc03582fc81071f74170405386c20d940f5867f159200d45c2837900a60e9c2d38a2308863cb2029cb8506ca227456480351ade020c25a80530b4e000c2218277088d020e2fd8a0d165e00d47288b8506ca22743928ac90c721264041858101be036c00189bd14aa0a3c03689fd01ea3ccc51a8962851f2e1401a8d6b0b4d05f6406830481072cbc5bf889d0e4a2b2431c808306aa1ebc0918631035605141348ab10caa0a3c0be437983d600d47288b8506c2102444e87250cce1f74323881d0ada12944178b4510660de41bf831783be0c5a1bfc6390c620dfc59781230c62233c26b89f513790ee60ef841718090a3e2f3828e86c334f401a8b8507160d8433485a71446110c1bb875517890e9e44e881d085a078412e43618bf634f46b783c90c2e160442a811e843b08745c240838d9e17bc28c80830f5d07561dc8c1b03a907ae1fd81ea843b0c4c29841eb970a07ac2bc8b7f06c211bc7298e3b1eea10142fd821d141a22c210ecf8b155213f417e875d158a08741d3888110f618aa1b0c1eb006a199c3348b850716169c511844306c111be31c847a88d31fa4176830e879721fc1e543bd8b62097a137c87f0e1609ba068c3091cde248c5e886811b8636fc7958bbb01a1020632688950bca120c1688a1d1a0a0f5c2c786d112a6256c4ab89470102379c34484d71a0e0a4c4678a7107790346719877d05fe03443884457970236f422b40d19036034222bc9a10c2508de08b823684df33d4276422384de1374763822280ef0e340ee807685c708fc2bd82e2881f13cc0df85c088073f3438643cd9f9a1a2a1c1cfcb0e190cae7e5883c860f3a7423f42a788fa11fa152cdd70b650a463378f1884bf37bc78c419983322e1a032c25f00c9009e0138b7e82ff05fc5bf427f8d422e12135c00f0e91097e09684ee83330e2c046819882df05bc48942378e3e143210fc267163212fa101c4e708de2f020f1c5df0d5102ae43f80aa83672e1c590898f0cda0b4423441979cce2e040a28a1d13ce31da0c4c905052106166fb8b811a4608fc6de857b1bfe34dc1f0806482eb0b446be416b955613d2096c18505c504a602e80e481571ed42ee8590812f16542bf812d054e025c1524085855e078a01ac08503be02140e9808503c200d45c38b271a8e02ac33e40fb913a19041d5833681db2dfc5c089a11b7a36a471a8e8509c902c67f1811e81572cfc59388d1155202ac3818723178a29245468a6704be0622055ca0d132e09fa04ccdbd170215a410140659796268412d40358132021401a81db03ba2e144018351142a074c0ef8b8703c20f6403240999b3200d601a808503a6077c5c381dd17be076c5c281e10c2a02ac04281df170e00d40b5861503a60784554890515a2026404281df170e2aa45c280350c2a074c0ee81db03c2200c44e85fb0e4a2cfc56780b101f62dfc73182370c4502ae1ec80aa806b00d47e98905010a2aa42d88d23047e37dc3528ebd1c6a1c4c0e78b811b7a15ec70c8df5164a05ac7688cc51d3a074c7058dff1c263d345c281291e462b1c5278d3707c215a42878f771d8a03b44108bd109022684506845d1e9236a413581970656155a01ac905010a077c5c38aa90b62348c11f8df70d4a3af471a8713039e2e046de857b1c3237d4592816b1da2331474e81d31c1637fc70981dd03b63d345c2812903c2) (ReplayFast.packedGroup 6 0x6da092c0250c2a007401a411996ca0fda07dc0351ca200d41178569170a000c30a8035004a007471a8ac7008a0e2c21d8445087a02ac7d78d7501f636f40c2811902d63c8a08ccf0d0c2a00d400e813d00d3046403481888233000c6fb8d23047e073c2b48d37025a38d470c816f1bea196415380450c2a3b447a6833300de38a4068cda701a102ae1c581df09562b540928305093616545e782050416050204bc9a902b1009604b8b87004a009a04bc025006a0d4c01380350afa038430a40279ca200d2012c097004e06cc04b8027033a025c01380251f5e02ac30a8b8503be2aac01a85750716326412886031eea129c255839b094610142a682d11cce14b41a8843b0b2a0e7c1f2841f07a6111410680eb0c2205d42cb8af70e0206ec0c840ab80ce025e013818f16fe2e1c3268b4901ae23a450e819701fd01ce1ef82d1023d017631b892317a21a046df8f2b17761dec17f80ab0e22382c039881a804f009c02e8b870089023656381c680bb329c0128faf004e15d45c2838b00ce3d3402e800315563c8c691823f1bee073c69b8569025a38641ad81df19320e5c7ba8f9b04a23c34202865f0736176428580fb1b7a03d471a8e29012e37d40b7818508ca3ad432c82e51786023207ac66b0391017663a802781ea063c013838f170a2dfc01a805d01ca15ca07ac18f01bf2e1c34d40279b322e140128faf031e04dc1ba803508463d9c0018df71a4615a469b8da901b2174411f81cf025a38645bf8615134228cc7688e35004e3a0c35281f5023212147428e0b028a0a1c5638f4d170e3c8c06f80f51f362f0c0ec83f5035507666de84570136370c0848bd1070e2eec79583bd0d32071e4db89851e5904de0018df71a4636a42e88d370ad22e1430a8b7f1c6a009c0a28287047e1a940e7812d1c3203644d08a3303ea3d345c38f23006a3c341fa8659054e37ec07a8f9b026e248c5e88bc3070e2eec79582e501da06ae56384b30862160207acb7f01e9063e5c280251f5e020430a80350c06126c24e8b7f05320e2c0ef81450956090c1a882a3055e107c6188c7109d60d042934135944622545638b7f006a1c942fd87590756014c3238ba9046e0dda040c4090c2a2c845bf865b1c5100960128b87026900960c78081004a0676426874f1556120c28f418f970a0204012813502d7077c5558b49006a0e2c255816b0cd2199c1d18337083e10a41e9844507a20f1c30a83dd092205cc5638e6705a205d42ca820d19163404380861104a2129c25181bb15ee06420b5c16b0716063c2de839e831f0e2c0ef818e832306742fe8c3c831f2aac5a48ac7143a0f5c6ab869105a905ae0ef864b07a210ea09ac0450103009404040ff931e14ac21f408181020e3c5bf82870a72078407f8081170e14e43f883f5032103fe5c0859481032dfc6fd80ff1cce2e047148c3f16c619ac04040ff8c9a2d2430a83df158e28741688e2916c62d7444a866b1766087c0c78264804b009401a81e681bf2e1c1fa8b21071e2cfc2be8369132a269c0f087f10b7612d413d83c90bee2da44508cb30da21b4c43b8f2106ba135c4078624804b037c5c38025008b07441fa80fe804b3c8c06f8d23047e000c6fb81cf1a6e15a40968e19071e38d46fa86a5042a36a42e880270e7a2dfc1438035038e0dac7a68b85170e0fd47868ac7091e268402e8e851c1600945c383f5091e0e3c5bf8b85006a04a409a804a804b36f407683091cde0a9c01283e9022a05ac0228dad1aea189c0d5892317a21a041be8bbb1e5636fc1118805171d071e5c383f5038e000c6fb8d23047e073c1c78e351a6e15a40968e1902de18546fa8f0d16fe36a42e880650cb20a9c012811500061854691823f1bee073c69b8569025a38641c78e351bea3c346d485d100ca19640b782a7170a00945bf82871e9a2e1c1fa803503fa131c6d6862702d606ac4918bd10d020df45dd8f2b05ca03b47f182ac838f074407fc66d023e071a012cb7f028a0a1c7a6835b006a3e6c09b802481bf037c653406787ea03fc03340df806a08bc6fd8b850716037c5558ac701fe078c61f8ac3109a0b7c0ef851f0c8e07640db41e381be37ec07f8f0d170a0e2c7a6800315562b1c30a8ed11e46348c11f8df7039e34dc2b4812d1c3238d46fa816f0332369c12d8659054e056c1fe80d11aea03ec6de41d987fa09746ab41b785be2b0c3358aab158e0e6c30d8d07080a2b546ba40fb8bf61c9444e80fb1889056e791815a8333185471440ff8cda2c0c0e883f501fe047a0adc39b0a1601ba06fcdfb02b636645bf8615028a037a0adc1df16fe0a1c30a8ade82333c8c242809e81ef2b1c25984310b2d03ae31786670a4902ae3bd82ff0e22206c1878e3314b207647d7407387ce01ca046c9231e562f445dd80f680df3e6c0db80aa8007000c0468380804b2f0c0374003800600d45c284231bfa0fec01a8003170a0dd421183a502b608cc5c38b3f120a2aa408c802507d628344d380eb044a0b340f1812282b708cc5c384af08620fd45548ac50c720b1c506815b0e060fb20c0cb87164e12f46a3416b828a0c04631402580062dfc7428b851c762cfc01a8c6d158e0dd42118b811e9e327c2fd872503020092033c06702d502ae5e180aa83032e1401a83b082730a44795411d8a921a8a07bca590ef62aea001c00307f5))) (q (q (ReplayFast.packedGroup 6 0x14c3f7806680a7007400a8b81000627ca00ec06f006a000c6a58025170e348c00a8dbd00c60b8c02a805315e238d46fa81f51f362e147a6808d008a000c01a831d1e1a38d42b48d3706b62e040af8dbd004a3c8c6918b7f1b52195c00e80ed1342189c21a8eb50cb20b945e189231e562f445dd889b14b229fc54783830e221c142828fc7133e3ebc101840118c618ec01f81870cc502360128b8707ea2cfc0eb8369132a07843f88357025e12dc001808196fe3242029c05300df00941c7406987b20cdc56382f11aea35aa029c0151702014a033cb87000600d45c284b9063a07ea029c00302be123200ac0530c2a00945c38b85002a000c01a826d0cda019c00a866d0006057c56b81d30cf60a6c6578391121e168a033c2b10e6e02c2032c003059200d200ac003006a0c740af84df16fe1324355818d03160e5400a8d6480a700945c380450bf600945c38b2115ae000c01a8b7f0c2a0fd444e872500ca2a3c53f8a9100a6198c6d685e7022e136c11e82ba80cb2e1c1fa8b3f16fe0a1c00181530bf62c8401a857d089a0da44ca818b0fe20d5c25a85810cc60f242f3858680c31df418684030e221c141e68c94807714b41788122804b00d413f800300ca2e14231802500ce06bc01d8061006a000c5c2831d1a660e2c335887510be197c30583a3075201a2032c02500ce000c5c2838b007600d4717824703be2b0c34982df0c35009603380650076000c5c28035063a0e2c030815f004a06bc12381df0cbe0cdc19e8feb158e2a3c5488a7f1aea14741f28d6b1d5a12d447286970b163cca033c66500c22c0c582803b0cda074408f861c80c7023c02ac2e3099900ee032806100762d940018a7f00aa2e141c5800303be12ac01a831d16fe0a640a484e716de017421c858d00c6142446a8d0f0a460a52032c0611702000c44e85fb152210ca030cb850006018403381af00ca00d4728824715860b7c034cac71aea1882032c06700c218540328055800600d45c2831d1a6622545bf854b0292139c5638d7505320e2c33581df0cbe12ac21d83d70392111421e80550d1231c447286550bce00fc1a4878280cf01841fb4065806a2e140018b7f0a96052418e84e7158e10e428484fb1aea0a641c5866b112a0fdc1f981731696159c1788d0f1ad6069420c8655068e018a030c00319fe000c01a8d4b0076000c30a815f1a4608fc01a8e511a6e15a409684c505f238d45c2838b063a3d347918f0d00c2019423684630cbe0d3c7d78f9b08760cf40648e0b15e20d6c6fa81df197607d4563866d01b607941f78659054e2f0c3bc8067080a12441e18f3712462f44669832b0e22206c2828fc7133e2eec79582e5011a3342033cd750a3a0f940758aab0652243c472823d0d2e2a7c799876b0c6a1a7a032c00302be00d45c2831d00ba2e141c581df095605cc29485370ae2153468740618cca2c84204866d0c85017601a8003063a1364280403b96fe009665d8003804a242401a8b850c2a2b1c001805d00c200d40128b8512122b1c30a803b00bb00d40128b850626000c47480d716922b1c484864d1d7228742f8805d170e03fa02ec025006a2e1418c831f1bd20c4c4848ac700063ae42f88a1d07be193447480d7169218540e1829313c22644133872313f2299407a8e2916fe322c261400380060174001802680bb00d40128615170e03844848efd16fe2e1c59f838f06d2078413e400380062e1c0228003071e01a2001c06700ba12140128035170a0c64001831f1bd2348c11f8df7039e15a469b812d1c323c8c1898ac70c2a3b447a689091c3a33547d78e0b11b204147cd806f1556277c6f38dbd013238d41f082b702de0194741809f17860ae45e8810901361194012824a80df00d40128b85158e019c02e8e1d1aea0c6418f8de90aa63dd45a582f1121208ec034c035004a2e1430a821080cf019c040405d824a3c345c28025006a000c69185691a6e3c8c1898ac70c2a2fc4484806f1556277c2618de71b7a055471a83e100ca017409e8069170a0e2c200861f055e10f405540699f5e01a202ecf23000637dc691823f039e00d40128b85062615a469b812d1c322b1c484806f1556379c71a816f1e1a3b446fa861513be36f41f080650c6e0a9c0928f4d01a23c8c0018df71a4608fc0e78035004a2e1418985691a6e04b470c8ac7121201bc5558de71c6a05bc7868ed11bea18544ef8dbd07c2019431b82a709861d2c0aa8efd024a0e2c18c831f1bd23d341ad8e290aea05f456a82ab1b4e1574098839b06760d3c25b85b10a160814232823d1c3e370c3b18dd100b903467d7819901a2056a037cb85024a3c341c58025006a0c64001831f1bd2348c11f8df7039e15a469b812d1c323c8c1898ac70c2a3b445f88f4d12121a945bf8da9003a26840a285d101b228cc0fa806f16fe0a1c01a8025170a0c4c30a8145158e0c645f8831f121203943ac886709c604d430f406f86de18dc07d889510ce379c5a38b430c4e01bc01a8b8505320a1c0a2838b1bd212ac0be8603094e01dc0f9849b0c3e048415182af087a0db45c8406f9f5e01bc12e84950c3d03ee30a80fa824b185408c804501f72dfc714402581f62e1c01280350c2a011400e40fb994e009c07d8ac3158e2e14012813d071604640928aab109a0b7c6f381df0792048c3238d751932) (ReplayFast.packedGroup 6 0x2dfc0a98b87089e308202ac05500522e042e38b7f02a6255414381e103be074c0ed81dd170e2cfc5fa8c37170a19d440181fb1446396456885fb095a0b34482893e80ab009c02a804d03ad01565c283270519013659f8047970e009a021c8cf01f22902020c08d010500fe5c28351014a098a014c029040100f65c381e1167e0da201dcb85000a2e1c0fd82c3065e03f2014cb85000a2e1c0148035167e00ce1b4838f1d7d00a6014802d14e60052016c0050a5d00a6014802b802a2e14002825280532e140028208804f00145c2400995a21972002c009000a3662004c0051552002402d4023893e0e62002c009000a01ac03685f10716028c01180dd000a009c2f8806d00d6002401580238012009c0214005800a2e04014800900ca009c14480051702057c63b8e6d0cd6077c2cf82af12120c7422e8a0d11a22dfc1c58023064a00bc4b98183029e200c03c8eab04320884327854d0a8e00b46828c710daa108421e83f104c100a61c5800900760e7c014803280772dfc24983228067002420d88d10512077c2cf82af0546057c01d8363006606a45548905008e183a01dc4ab012a0f12019c0090512077c2cf82af054600ec5c8402f816a2dfa011c31d0012009c0028b81121211745bf815f1cda19ac63b8a0d020e200c755864f1a0a1a342a7400580522dfc0028009004e01941224005801200a45bf8e7d004e00cc0028909064e17ec56b8ac30f3500161c5800903be0014349803300522dfc46880271cfa19ac1cf803d0246002403281df0d262dfc1448153005e008a01ec635007e03cc4de402395521762002c033071600a45bf800911a2019414481df02a600bc0138e7d0cd6090c177846d08ee11e40028033071600240ef802916fe009c2028b2109221c942368e7d0cd60bbc31e8a6510320f943208d04800b1c9400288031d5617ec56b80e715d100161cf803d022601e4755864f007e048c09f85d904d2008c5588117008205ec110800503dd00fe36680b7007e0bda01ecb7f1cfa022401e85fd0046048c5d380b7007f288c2ea40238bb209a4558802280670e2c0148b7f00122344032828903be054c017803314ce1c6c01f847708f201342028b21092218f2026c71b14ce0024032828903be2dfc0a9802f04860bbc2088a411562045c065802302f62fdc06a818b02263aac0f4864f105e031c7a7403f94ce114c269403388da114c301402f96fe01a406a868480530024539832280131854001803f032a002402a8131002a354c0394009800633fc0ef803f0716019c001815f006a0c74004801511d228745638eb91e0617f40268029074a00cc19e839f1556179c1a68347066200bc317863509aa05d440c846d0179013600a838b007e000c0ef80350b060f442d3403f8812009c00a864d167a000c0af81df11d228744f0803f0526279c7f5403f81ae0052013c027007e08d4107803f9a660c0c01f8ab918062e040fc838b03be2424197832d01260bbc0fb804d072602741d087ef143e15d46aa8541080a23442048a0d0a0d013623a832d065e300c1c581df0726044404e80870742363c29f8133080a2344506804c80770d8c01d403f80ca300c5c0838b03be2dfc2d589b91cfa228401f8797065e0cb456b839302220e840998b7711a228342c6804d0fde3a4443483f6809b2e0456b8725014e0d9c5a588e504e2050c2aa80af012226fa01fc1df16fe26e4159815305060e2c23684410aca0d8c01d84f709aa2dfc6018b811cfa113c23a403b8a9a07fa018c6950d0d00261c5800880532dfc143826b007e090c0c381788013000c01d80290012021430a40098c2a00ec0148031009a000c00488f115122a04549816d004e02c405581df002a24241cf824304e62dfc06182df0ac20dcc05c8123143a25dc49a84e900ce14b444686288077009c058800303be005401d805599fe000a01dc61511d22874563805d08da0f7c1688b491fd6396c3338d00805300a400180b11702077c1c48b81152617ec2194029807602c40ef80351212169c1d180290852015201dc0b101a2077c255802700060a1c5bf8015169202c405581df1212263c59080c908c611b41cf8feb01e200ec2f88c0c81a303440ef84aa81a3077c08c82748193077c1e240b9931e2c842d687168163000c0a98b7f02be31d2055c03500061942054c819002a2974061846680ab23c41e0404f82c6076c1c78c20800b001402740259e1a2e147918923004a18fc1ed8055023a3b442e58983015216fa04ccebd1c3223646fa89b51d46110c4c183db076e026204fc041034e05fa04dc065028d02664db898508a1023e1df82f90b7237dc0e7408d93ea27dc2e4406f9432055a034cb7f09c20a5a033c00308c602e202ac9a900a90196124838100ce09245c0810b00ce077c124890517020194080406784922e04033875b15a2327c0c0406784923d3a032c2491c21018e24381ac80ab3c8c7868311079d014e2ac85a5082901166688bbb18de04e2012cd85039a21c200ecb87097a158a00ac06f004a2e1c022801d002a00d40018b7f170a110c09482d2803b009406f4015803a014c0128b870fde00545c08b3f112a19ac01a8003170a0c74136806880a700545c08003170a00d400e831d02be00945c38065008a000c01a84df02be2dfc2648c62803b00945c38b3f003a)) (q (ReplayFast.packedGroup 6 0x2dec2048c5f132e26542e7801716fe00541a88a0f02a631dc33b8f5d03c22cfc0108b7f02a600542008351141e00bc0c58dbd1e9a3e6c76885b11d7a34dc0df801500ca37dc0e782f900021ee470c87390e8e3c347918e351bea26d41538bc302be2e1475f804f021e0a242e18e0b11b22cfc63b88d106a210bc5078b7f1b5200bc3478025035206f42e68dd502b22f4412688b5135233446df8c6f1e561f8c5dd87e914b201841ac82f31e5900865c085fb095a0eea00cc997132a2e042c08f4e802f1024115400b931e00545c2828908120cbc196897b0016113c61b898f002a124c5c2832f065a25ec648848080172e042ca822a800300ac0008b810b8e2dfc5c28005002e070400580770032013c401401980022e042e38b7f002e07040158029170a00145c38021186e01540328dcf0b922bac016807f027e07146e881cb051200641a88337141e111401f824f077500b608b8023822a16ba010c0011702171c5bf801703822e1403b8021001617240028b870046045c08a810710062c841a88a0f0085008e0008b810b8e2dfc00b81c1170a00a4015800b00f6054c03f8005170e0a24032811b1cb2008c202821704aa2b3a011cb85000a2e1c01580011702171c5bf8b3f0052002c03d85fe804300045c085c716fe002c5c284250056109c00b81c1038a37446e781cb06ea16a403b835116f611144018b910ab6026a005c0011702005c015895501d201540158b85000a2e1c0148b5f16b200045c080170b92232c59f800b11962d7c5ac8dd11b9e1f0c3e48aeb162e19141da8981006216da005c021011a002a010c4971602007e5c38aa9164200b42ff4017970a00145c3802b00022e042e38b7f0052374400b8b65029600045c081b9002f2e140118375002e008c2ad80011702171c5bf8153003e37446e781cb004200ac14e402380022e042e38b7f170a00842d58029000a2e1c0a9802b003e164c5b08b5b10d6217c00b84051ba2373c3e187c9009e234412c8037170a30dc03a88030cea17ec5118022806f13442da80b31a0900860008b810052171c5bf8153170a00ac00f859310be01ec0028166803f2e140ed81dd100600840ee8b8503b6200c0e98029005600045c085c716fe01ec0a98017080a234400f4017970a00145c38001170237446e787c30f9200a40078017006e005c468800f00e22e140028b87005600045c085c716fe37446e787c30f9200a40a9807b009e011c014802b170a00045c085c716fe01ec0a98005170e11840328803065e0cb40ee8079021e359410d885f16b62d842358041092e2bd461b85110c9e089c4154047803e16ac7ae885f10d62d6c5b082590826288c2fd839c806f2d645af8259170a00145c38aa911a200045c08497005b26544cb858108e1007e5c28005170e00ac0008b8105122cfc72c80ad06a2283c4de80f30175005e007802b00022e042e38b7f0136005c014802b170a00045c085c716fe01ec0a98005170e2d9400f402180563b2200fc0570141005e0008b81155206e45c28005170e00a45b2802b000208c2007cb85000a14f2005c9fb0c8900060158029002e2e140028b870056003c6e78dd113422dfc3eb85e9036a2ed425480550052002c42f8c7714ea3b04016897b004200045ac83a3066e283c21784211446111402d8b9100e205a40318455172d005e00b81e110ca29d200bcb85000a2e1c015800f1b9e37444d08b7f0fae01541448029002e00b45ec8b6516b22d7c56f8ec10ad607b4010800107460cdc59f8a0f144600dc02d401780522e1400f8401000a2e1c59f8dcf1ba226845bf87d7095201545ac8b5f00b6005c2438b93076a0cd4037401f970a00145c38b650051003e023802b0052003c5b28a75167e07845af8b591b9e37444d08b7f0fae12a402a80490802017400f819b002e0ed45578e950ece0eb202ec5150276016e4d08b7f155e241402e4049801e26845bf80c0801f011c0148b65001d005e320884718ad003e0af8dd11b9e06d45da84a900aa00ac0148057002e003c0088c210802077c0c382af170e2e14197851b14fe2d645af8049007e0d440b48a0f0759005e0af802b00b6005c6ad405b80aa26845bf805b157200a4015815f00ae37445c2800510062e1c75f8a8f167e0afc59087710bfe153c61b839e80b7057c02d802b0052356c02b89a116fe01545578a8f170a200c02e813b00ce0b6c28a40678276145411682d680bb26845bf8dd11b9e17a416685e30829016e6e781db03e2060c13940578056043a02ac055005600a402d8057008d016e095802a80ab00ac095802d008e00ac144802916ca2e1453a842b170209e41a885c711420c645bf834b029a0e346f985a70cc23d8a016c15d02a217e45c0402b970a01540158b7f0976011c02d8035002a00b46368b210b35015600a802b16fe26943ea8b850526015202dc0470052000c5488a87151e00ac5bf8aab002a23a401a85c71702373c6e887d1134a1f5459e8b5916be2e1450e8c2f00b6373c6e8802b16fe1f443eb801506e2015202dc4bb0152140c077826d162a144a02ac015000a2e1c59e88e9005a1672015cb85005200ac0e98005170e000c5b28c90805700a44d08b8100062b240a98287002a011c5488d731cb2033a014c02b00522e0402a8027007a228c1034055804e01540148b810b8e) (ReplayFast.packedGroup 6 0xc001000a000a000c0010006014c5c04001802a00045f74003802a00041448007003e000a003c001002a001c0e98c21004e0af2003cb85000200540e9828900ea00240068f5d000e0aa4610827902aa2dfc401816511420d4419b8a23002a283c5398b810bf6003c55c88d100420e141cc800a801b0024001400b95722e042fd8ad7008a0a143b8819e8013000400a81d314e900065c2804d0002002c01981e100120124001400980122dfc0a9800c801300242fd801080130024008cb8102be0032004c7450e4a0022006c00d002500260048345009a2b5c63a803902be1ec43da800d024d0026000804f064e0024003848a801b00540f080331841002600680110012004e000804d0017003c01b4009802a0784019833e800f00540094001970a00bc000811700462dfc00a8c37001200040058117003204340178035005a001c00b801d1d82200c1d18a150cea288c5488a8f006200a4144834513ae00ec0af802b009a0bcc0238c8d0e3a010401f80c508b619cc2ed81030911005e08b85af022a2dfc1d940078002045c0178b81002e2e04004800b0002045c0168035005e30dc46880070b5e16041d18115008628545bf8025007d005e2d7811512b22dfa004c001022e00b401785af001204544868b7f002e000408b802f0b5e005408a8b7f00a200f453a4017858a2e02005c015000200b401a802f14e601545bf81150016005c00a8c37006a00b400582c108560a24026802b0b42012c30f8607025609e45c08a231916228456885fb00ad005e0048911075e005c5c04057895a038a02ac0550096005453980090b2e017c2bb4055802a29cc001c0031701012e00a82890256012a013c0150361002e013800a80a7009c11c4051804e01f2000c0270001005e0138017170d006601380188013009c004404f804e2dc2021c027008500fe013803e8097009c1744041804e034c5c34037804e17fa01ac027006d00ce013830a805f009c017402d804e00b2015c027005500c601382dc8053009c16c4015802a00d200fc1d3157e0122005cf090a7a0682002c005004e3c2400584ca800b2e1400f80051e11007e00f8b85000a14f4014401f8b1200744828cea803b3c2401340038006009c00f88a3003a00cc02081170002158a00ec0270062012c02c801c8097007c00188a3045100c6013801f0006228c56480310961007e01381e1062a007a024c00314e9002e554825710c20c6c0054035800600d40af8614806b0124013829f006a012c01a85f1004e0a7c29c81e11879012e4f88338806b009c297804b0a7a000c01a8b851a960c742f9404b804e299c15088e90e3a2b1c52f4049804e000c14f853903c20202023cac71e5900f60ef803c808b07545c0400180022e1a00cc019170d00260048b86808716645c340419f262e1a01fc4bd170d00de4cb8b8680671fc45c340318fe62e1a017cc5f170d00b64ca8b8680572c045c34029970e1fe44cb85d280432ae40104025955e05da010c5e10709006655c82be80170b2c5c34009967e0d5c2f64001932a265c00580011702012a000c00b132e26540008b650b121a9a000c00b131e00545c28f4d132e265461b8a751d82076c2908905002e00245e880011b7a1604568895915322dfc558895f028a062c34e40019c6a00540328df7019a00a4720801514ea074c70580651bee00a446c812b0b623b4475e81db1d8238d40008cc500322abc2cb8c9a80332dfc6d484a1004a34dc0158fe4801330dc4c7800b001200545c28a750256241476081db0a42074c7058e3500ca37dc7918001003234dc7b2840b16fe369c786841d12b2084c6de81cf0f7202640b782a6803316c47688ebd037e073c04787130e8e00846fa8e19081e0c840b840099e9a15bc005898f120a002400a82891eca11645bf8161155e326a004c0190016005c4c78015186e3c8c2048997132a34dc004402b8d1e025a014c001081e1ee469b821300a100960848024804316c47688ebd1e4633141738307090a1032004ca75007a2d645af83b3170a29d409589051d82076c29081d31c1638d41448b7f1b52257c0a28171055e00843478dbd03161564004402196fe051404f85b1120a3b4475e80651bee0a247a68b85000205646ea89a90042014c0d481a30c4e2eec7958dbf04be3c346c688bb0326334421e824c80433af44b8896f08920bd402240198016263c00a8c37170a29d409589051d82076c29081d3167e3af470581e11c6a01946fb82891e9a3c8c204899700020d6c56380f71bf61dec00f84b316fe36a404f8b5916be0bec6de816109421c4469b87050d1e0c3c6ea82ed003226ac4d183d51e1a3ce468587e91b5619243f140198a9e112c0458103097a02fc0624017941a10244c7801514ea00f45af8b59167e04ac0f08c5f0b9e0eec2258b7f0206257c3208c568017002c010898f002a2e1414480190b862cfc00b81fb02be31dc75f8c37066e265c4ca89050052288c6a780d3158e1822014c98f002a30dc2498905051200642e18b3f03f6057c63b80171d7e0cdc5118351141e275c2048997132a2dfc55780290bee12f433882f308bd00a620e82890b86057c63b835f167e3afc50784ad08a20b3c019871d16b21832010cb85131e30dc00a800b066e111451181fb06a2283c48c89d70926))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 13, ReplayFast.get4 done.1 0] = [0x8a40410a00000800000a000000004000000008000000820000004000000, 0x8a40420a00000800000a000000004000000008000000820000004000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x8a40410a00000800000a000000004000000008000000820000004000000, 0x8a40420a00000800000a000000004000000008000000820000004000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 13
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a40410a00000800000a000000004000000008000000820000004000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8a40410a00000800000a000000004000000008000000820000004000000 (by simp)
  refine peel_all [26, 53, 59, 87, 122, 157, 159, 183, 205, 207, 212, 218, 226, 229, 231, 235] 0x8a40410a00000800000a000000004000000008000000820000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j15.mp hpred)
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
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a40420a00000800000a000000004000000008000000820000004000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8a40420a00000800000a000000004000000008000000820000004000000 (by simp)
  refine peel_all [26, 53, 59, 87, 122, 157, 159, 183, 205, 207, 213, 218, 226, 229, 231, 235] 0x8a40420a00000800000a000000004000000008000000820000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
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
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 (by simp only [e0, iff_true, iff_false])

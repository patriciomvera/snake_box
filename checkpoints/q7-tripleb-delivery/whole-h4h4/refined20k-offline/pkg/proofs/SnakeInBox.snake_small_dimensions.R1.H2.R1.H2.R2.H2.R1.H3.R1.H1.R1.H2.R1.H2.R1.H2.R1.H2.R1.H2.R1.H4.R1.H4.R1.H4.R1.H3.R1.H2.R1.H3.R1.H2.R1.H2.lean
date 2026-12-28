import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61b43584b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x17a2b44e88d)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e23bc758af)) (.fork (leaf 0x13e23c4580f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12681c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfe1dc33837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11e80c)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62744d88b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xf85e925a)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f23646a899)) (.fork (leaf 0x1021c434851) (leaf 0x1388c0))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb0d5a2b2)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e2644b893) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x129822)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e63ac71863)) (.fork (leaf 0x14624c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd0d9a244)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xde19c17827)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15687c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x105603262)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be35c63857)) (.fork (leaf 0xfa1b43584d) (leaf 0x13683c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17e2dc578a7)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16626c49883) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe35bf37c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x120810)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xba1540e815)) (.fork (leaf 0x1ba2744d895) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xff5f725e)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x125643274))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0xb8d6a236)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b22644b889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf05d9256)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15a2744688b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd7da8248)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4e891) (leaf 0x63e))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x133836)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(finish h)⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xd618c2582b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1722dc4c897)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1a224446889) (leaf 0x14585a))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0xe0dba24c)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x11f80e)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1322240c809)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xfbdf025c)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1e61ec39833) (leaf 0x12163b272))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb4d62234)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12a8a4)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19226444809) (leaf 0x141852))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xd45a1246)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x10960b264)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1de1bc35867) (leaf 0x13783e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3946a8c5)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2744c895) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe65c5250)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x2022043f861) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x121892)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ba2744681d) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1025fd3f8)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ea1d432835) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbdd742e6)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x5602c)) (.fork (leaf 0x13e2744d893) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf45e1258)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19a2b44680d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdbdb024a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xee1cc2b853)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x10de14426)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea35462855)) (.fork (leaf 0xde1ac2582b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1be33c4f88f)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de3ac5786f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdfdb824c)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc357f2fc)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x12620c09803)) (.fork (leaf 0x17627c4d88b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12e8ac)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1e61d439853) (leaf 0x11f637270))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb2d5e2ba)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xea5cd252)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ea39462865)) (.fork (leaf 0x13224444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xd259d338)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1622bc1882f)) (.fork (leaf 0x1be27c4b88f) (leaf 0x15787e))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21bc3384f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1722dc5a8b3)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2644a893) (leaf 0x14785e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe45c1380)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023846f8dd)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xcad8e240)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ba2844e895) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x130830)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfa1d432835) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbbd702de)) (leaf 0x17a2c45688d))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x85)) (.fork (leaf 0x1722844c889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf25dd256)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19a2744888d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd9dac248)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xde1ac2784b)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x10ce12422)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 7 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ba36c4e89b)) (leaf 0x15a2a452825))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x12e25449883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe25bd24e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xc758723e)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2844e89b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x12f82e)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12363f272))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xb6d66234)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x10ea1b)) (.fork (leaf 0x10d197) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xee5d53a8)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd5da4346)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xba15426845)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x2b9))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10a60d264)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c23646b859)) (.fork (leaf 0xde19c2782f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1be36c6b8d3)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2744a815) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe75c7250)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e6394718c3)) (.fork (leaf 0x2022043c861) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xced96242)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xf616c1d81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1558fa))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1035ff3fc)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3546689d)) (.fork (leaf 0xee1cc33857) (leaf 0x13c848))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbfd782ee)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x73066)) (.fork (leaf 0x13e2744d81b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12d82a)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xdcdb224a)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023c440871)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1348b8)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61bc35863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da3345688d)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe3bc758af)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdf5b724c)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xee19c2b837) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc2d7e23c)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b62744d81b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf95eb25a)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11e635270))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb1d5c2b6)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe95cb252)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3b472865)) (.fork (leaf 0x18628c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc214427849) (leaf 0xd1d9c244)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7e0ec1782b)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x105e04406)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xe21bc35867) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da3ac568ab)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13a2644a893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe3dc037e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1101df)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xc9d8c240)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xea1541a815)) (.fork (leaf 0x17a2744d81d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xd619431823) (leaf 0xffdf83ee)) (leaf 0x1be344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21d432835) (leaf 0x125e44274))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb9d6c236)) (leaf 0x1da2f4568ab))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023fc60881)) (.fork (leaf 0x1722644a889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf15db256)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2b44688b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd8daa248)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xa213c2684b)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x10c611266)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 7 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [85, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61ec3584b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee35c5b897)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1a228448889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12781e)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc658523e)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x19222424809)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x151872))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfc5f13e0)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1e61cc31833) (leaf 0x12263d272))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb5d64234)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16e27c4b817) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xed5d3254)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d638c5586b)) (.fork (leaf 0x11e23445883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd55a3246)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2b5))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x109e0c264)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 17 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b235c6a899)) (.fork (leaf 0xde1ac2782f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ba36c6a8d3)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe6dc6250)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d6394718c3)) (.fork (leaf 0x2022043e879) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xcdd94242)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x102dfe3fa)) (leaf 0x1be33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21dc33857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11d88a)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x6704e)) (.fork (leaf 0x17627c4e89b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf55e3258)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15e2444788b) (leaf 0x145683504))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x20238440861)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x10e615428)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 23 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17a2d44e895)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a224447889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe05b924c)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be36c6b89f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc4581300)) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x18620c21803)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xfb5ef25c)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e61ec39863) (leaf 0x139842))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x11a804)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e27c4b893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xeb5cf252)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1de3b4758e3)) (.fork (leaf 0x19224444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x123816)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1328b4)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 16 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xde1ac3384f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc5b8b3)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2744a893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1288a0)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023846f8a1)) (.fork (leaf 0x2022043f87d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xcbd9031e)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xee15c1b817)) (.fork (leaf 0x1ba2844e81d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x101dfc260)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea1942a835) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbcd722e2)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x87)) (.fork (leaf 0x1b22e44c889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12c8a8)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19a2b44e88d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12589a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb215c2a853)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x10d613424)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1b435865) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17a2d4568a5)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e638c698b3)) (.fork (leaf 0x1a625449883) (leaf 0x14d693524))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61cc3585b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xc7d8830e)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xde13c1780f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfedf625e)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xea1cc32855) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb7d68236)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1422644b889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12b826)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2444688b) (leaf 0x142854))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x124818)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xea1942a845)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x2bd))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10ae0e264)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c23646a899)) (.fork (leaf 0x1de1bc3382f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1da3ac728e3)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x10e195) (leaf 0x149862))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe7dc8250)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14622c41803) (leaf 0x140850))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x122814)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x14227c1081f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x131832)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3746a89d)) (.fork (leaf 0xee1cc2b837) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc0d7a2f2)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62744d893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf75e725a)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15e27c4788b) (leaf 0x146685508))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xdd5b324a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023f44087d)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x110619268)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1aa34c62855)) (.fork (leaf 0x1d61b43582b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ba3344e88d)) (leaf 0x16629451883))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e23bc678af)) (.fork (leaf 0x19e2bc4788b) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdedb624c)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11e88c)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf8dea25a)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f23646a859)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11de34270))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb155b2b4)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2644b893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x1298a2)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da39471865)) (.fork (leaf 0x18624c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd159b244)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x105e04262)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfa1b43284d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1622bc568ab)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe3dc024e)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x10d1df)) (.fork (leaf 0xf61ac2d83b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x120890)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x13a2540e815)) (.fork (leaf 0x13a26c4681d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd619431843) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23746d89d)) (.fork (leaf 0xf21d432855) (leaf 0x125643484))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb956b236)) (leaf 0x17a2b4558a5))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422644a889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf0dda256)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19a2744688b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd85a9248)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee19c2b847)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1338b6)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61ac3182b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x17e2dc4f897)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3d479873)) (.fork (leaf 0x16228448889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe0dba372)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1be36c6785f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x11f88e)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x15222414809)) (.fork (leaf 0x1b62ec4d893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xfbdf03de)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1e61cc31853) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb5563234)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xecdd2254)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1922a444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xd4da2246)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2b3))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x10960b414)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1378be))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1be35c678c7)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x148860))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe65c5388)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x2022043f841) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xcd593242)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x102dfe260)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21dc39857) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x5b036)) (.fork (leaf 0x13e2744d88b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf4de2258)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e2444788b) (leaf 0x145683286))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdbdb035e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1b235c2c857)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x10e615266)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61bc3584b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de33c5788f)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14224447889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdfdb836e)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1021e43a859) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc3d802fe)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x14620c11803)) (.fork (leaf 0x1b627c4d88b) (leaf 0x150870))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xfadee25c)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb355f2bc)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xeadce252)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ca31452865)) (.fork (leaf 0x15224444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd2d9e33a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x720dc1a833)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x107607262)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1bc35867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc5a8b3)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2744a893) (leaf 0x1478de))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x128820)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023846f8d1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13666527e))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xcb58f240)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2844e88d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1308b0)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfa1d42a835) (leaf 0x13b846))) (.fork (.fork (leaf 0xd214424809) (leaf 0xbc5712e0)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x7)) (.fork (leaf 0x1b22844c889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12c828)) (leaf 0x19a31461845)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19a2b44888d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12581a)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1a233c2884f)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x10d613266)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 7 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be3646b857)) (.fork (leaf 0xe21b435865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1be36c4f89b)) (leaf 0x3483905a0a814a28842024))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13625449883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xe2dbe24e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xc758730c)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1422744d81d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21d439865) (leaf 0x13a844))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x11b806)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x110a1f)) (.fork (leaf 0x13225c4a889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xeedd63aa)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13a2444688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd65a5348)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xda19426845)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x2bb))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x10a60d418)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 17 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1f23646b859)) (.fork (leaf 0x1de1bc3384f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee3cc6b8d3)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe75c738c)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e6394718a3)) (.fork (leaf 0x12622c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcf597242)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1422741081d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd219422825) (leaf 0x103e003fe)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba3546685d)) (.fork (leaf 0xee1cc33837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc05792f0)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x2102202402803004)) (.fork (leaf 0x1762744d893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12d8aa)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1da394668ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x146685286))) (.fork (.fork (leaf 0xba15422815) (leaf 0xdcdb2362)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023e440879)) (leaf 0x340380600a113c26048020)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x10fe18268)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 4 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 20 1 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x17e2bc4f88f)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de3ac678af)) (.fork (leaf 0x15e27c4780f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdf5b736c)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc357f23c)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x11620c05803)) (.fork (leaf 0x1b627c4d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12e82c)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1be3746d85b)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb255d2b8)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16e27c4c897) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe9dcc252)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1da39462865)) (.fork (leaf 0x10ea1b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd1d9c336)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x106605262)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(conC h 6 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be35c4b857)) (.fork (leaf 0xe21bc3584f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1de3ac578ab)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2644a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe45c124e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x116a2b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xca58d240)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2844e895) (leaf 0x153876))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1005f93f0)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1d432855) (leaf 0x126645274))) (.fork (.fork (leaf 0xb212423809) (leaf 0xba56d236)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x5)) (.fork (leaf 0x1b22644a889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf1ddc256)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x15a2744888d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd95ab248)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xbe16c2784b)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x10ce12266)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 7 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ac2582b) (leaf 0x114621440))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x14227c4e89b)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1a22c448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x12789e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xc6d8623e)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1422744d895) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfcdf225c)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61cc29833) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb6565234)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xeddd4254)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13623445883) (leaf 0x13e675282))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd5da4246)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x20230440841)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x2b7))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x109e0c416)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 21 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 17 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe6dc638a)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d6394718a3)) (.fork (leaf 0x2022043e861) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xce595242)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15587a))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1035ff260)) (leaf 0x1de33c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc39857) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbf57723a)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x6a054)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf5de4258)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15e27c4888f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdc5b1360)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd219c32863)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x134838)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61ec35863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ba3544e895)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14224446889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xe05b9370)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xfa1ec3983b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc4d82302)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x12222408809)) (.fork (leaf 0x17627c4d81b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xfb5ef3dc)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1e61ec39853) (leaf 0x1398c2))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb4561234)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12a824)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de3b47586b)) (.fork (leaf 0x15226444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe214427811) (leaf 0x123896)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1be27c4781f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x108e0a264)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xde1ac3382f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ba354668c5)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe5dc4250)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x202384688a1)) (.fork (leaf 0x2022043f879) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x121812)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x4207c0e81b)) (.fork (leaf 0x13a2544681d) (leaf 0x154878))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1025fd260)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ea1d432855) (leaf 0x128649276))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x4f01e)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf3de0258)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2744680d) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xdb5af24a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xbe16c2b853)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x10de14266)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee3646b857)) (.fork (leaf 0xda1ac3284d) (leaf 0x115623444))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1da394568a5)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e638c69873)) (.fork (leaf 0x13625c49883) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe35bf24e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1be33c4f85f)) (.fork (leaf 0xf61cc3583b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xc8589310)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x7a0d40e815)) (.fork (leaf 0x17a2744d895) (leaf 0x152874))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xfedf63ea)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xea1cc32835) (leaf 0x124e42274))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb8569236)) (leaf 0x17a2c4568ab))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722644b889) (leaf 0x14c868))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12b8a6)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2444688b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb615429843) (leaf 0x124898)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4e899) (leaf 0x2bf))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10ae0e41a)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 6 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc2782f) (leaf 0x138840))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc728e3)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x10f195) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe7dc838e)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e63ac718a3)) (.fork (leaf 0x18622c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x122894)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xea1941a825)) (.fork (leaf 0x14227c4d897) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1318b2)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3746689d)) (.fork (leaf 0xfe1dc33857) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc157b2f4)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2402803004003004)) (.fork (leaf 0x1762744d88b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf7de825a)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xdd5b3364)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023fc4087f)) (leaf 0x1101a1)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x110619430)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xece4798641120e236a1d6c7ad07590e9e4b981e1001e215442d857d0ffe075c367863b074d0eb64b981e1001e0e7c34f87af10aa216c2be87ff03ae1b3c1d3c6ed122e18221cfc63b14461a843d7885510b615f41c9c7ff03ad0e46251838b91e6190448388da86fb08542464379844208021aac9710e42192c1aa43778ece1e621b8c86f0b0616d21aac97109da23cc338434b87860f2c04583e703b10bd614082f4869307ac362860f0c110d1e3628343927a248a19ec20902fa07f219cc17304010c7e10089d103f50c7619a833103b10c4649b88fd12bd0c3e3e887cb03b90c361cc845885ef20c417b42fb90ce217c4c242f985ce204417bc83503b90bd613d81d285df043408781d8839325cc0e489c303890b9e4bb880d03822042172c2e305be074a15dc2bb05820762170cdd11bc1099e1338c5885a7099c62b42d184ce3152167c26718a508ae1158b76859b08ac5ba42cb84562dca164c22b16e10b1e1158b6e846308c45b442c584622d9a15fc23116c90af61188b62856f08c45b04235846a2d3215ac23516950ace11a8b48856308d45a342af846a2d12156c00b16790aae1308ae68553098457242a784c22b8a152c26115c10a8608c8ac4849f093c55a429f849e2aca129c253154d09a61298aa484672a5c134823315110a761348a84853725a43bc429992d2186a14bc96d0aad0a564b4853a852725bc04b838901fd0a263fb888910a109de3548a0b0d4d09ce17681d284df17b42f7898484db040c4b74267989a0004627402f92de03fc017810484ab22f445f81d6848b25c433b8a010ce908ee55e8abf010b14e404289768137155404d8972846b2d040f58b4284632d745af81418c4e25cc0a08978845f2de45bd822d8c8625c2115cb6b03de2db2076cb2d165626ec58040e7962a039c58b400b80162c9c58a8b17023a002c11b8261164e03b456b8ae715f2002c1308119164e03b45948b0d161e2c0457a8ae504da2b5208ecaeb136e2bb2076cb17162a2b344d58ace801709bc076826115d208dc56d82551596093c55d811d045a08bc11882350456002c6ef8ddd1495002e0058a58845708ac5334235847629c2118c23514fd08be1188a8e845b08b454f411d848a2ab2076c261046e0464127825315fa2bfc5758aed15ce2b5c56c8acd159e2b1c55a8aa701da08cc1178a8715122a0c53b811d14e903b654b8a91152603b4133426f84c208dc08c8b1116262c041358af915ce2b64136cac5157a268c55f426b96022bac4d98aec84d309a453981e114e909a61178a7684cf170c4b7426195ba07b456f423782320954564411984c2099c11b8233045e2a6454d8a93150e2a245418a77023229d2133c253155109861278ab684ab09541298245155509561278ab884a72a840018aa2849f2abc0f48ab0848b08b411b8a9c845b08c41168a8c846308d41188a7c846b08ec11a8a6e847708ec1228ddd1bb62922122c00b14ad08ee1158a64846f08b41198a8a845b08c41168a7a846308d41188a6c846b08d411b8ddb1bb2291a11bc00b14a908d61158a62846708b41178a78845b08c41168a6a846308c41198dd91bae2912119c00b14a508c61158a60845f08b4534822f046237546e98a408463002c527422f84562972116c22d045e375c6ea8a42845f002c528422d94be08ae4b58a5a8017259c5264009801227fc0054223801227f40054215801227ec0054211801227e400541f3801227d400540078012275c0054005800a265400341ef800a264c00341ed800a26440034003800a263c00340018002263400141eb8002262c00141e98002262400141e18002261c00141dd92da25a44c041d992d6259c4bf41d792d225b44be41d392ce25ac4bd41cd92a6002a0e3c9510015070e3c5800683831e2400341bd8f0e001a0ddc785000d06e63c18006835f1d7400141ab8eb6000a0d0c759000506663ab8002831b1d4c005418b8c6a001a0c4c631000d05de317800682e318b4003416f8c56001a0b6c629000d05ae303800282d31804001415b8ada001a0a8c56b000d053e2b48006829b159c003414b8aca001a0a4c563000d051e2b08006828b157c00341438aba001a09ac55b000d04ce29080028257146400141298a2e001a092c515000d048e289800682431444003411f8a16001a08ec4d70005046626a8002822b001c269800481f7001c268800481e7001c267800481e3001c266800481df001c265800481d7000c262800081c3000c2608000818f000c25f8000815f000c25e8000815b000c25d80008157002425c800a8153002425a800a814f0024257800a814b12a400440a384da0012050c2670009027e1198000813b053c002408b829a0012044c14b000901d60a4800480e3051c002406d82860012035c0af000901a6056800480cf02ac002406381520012030c0a70009017e052800480bb028c002405b8142001202cc09f0009015e034800080ab018c002404b80c20012019c05f000900c602e8004805f0164002402d80660002015c031000100a60158000804f00a40004025804e0002011c025000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x1cc40fc817f038e188c187814b09121bca07bc4bd12e6026c254874512f225c4219886f0f32108c07b8131031225dc3cd8371088e05a40a08623061e052429285b7033a075c3b5846d072e110c1e183c5083a0f941d98225042e260c197848d06320c6c1fc83d4896b1d043a2826c8913251c4a58436884f1e644b885330a5a0ddc3b7818903ba075c356863b0ce90ece2bb896e86e3052c1d941898f3214cc0c441b7813612f425489a712de1414448821f0895062629683770ede075c30581dc81ef21bc2988426813721bc4b887210c7a05dc244409992e223cc0128023004e00dc01d803112e203e41b8886f096a06dc4b987450136009c0188025004600dc01d81e1007203e425a886f0f3225c41b881b712e61d14006809901ee1ca4399873103f205fc207879b089a1f340e3862503ae06ac48383e081ef00940118027006e00ec018897101f20dc407b8188813725bc04d85051122112a25ec099013625ba25dccdb19d510ce320890711b506de4d381b712de10cc0fc44b99a6607cc69a4189804a008c0138037007600c401c897101f20dc44b789a703c2000c04c8973044e21bc3cc800d0b66108c207879b0f960624223862503ae06ac32084b7920e238a257cdab095d12d601b803b077a25c2259c96f0442040a258c6f712e5122e2c1885481f3122c07c897107a2116a10ac2151b6912be10a8db286130c244bb40f98916009c01280f90e7e1d2c25440f98916026c07c84948893112424a874b095112b64b8867f0d1619ca213c52b084d05a60988169088e05cc0d9846d034d12a60fd89cd03ed129e22484950e821d2c4b9817303ed126e4b8872109351276187879a8937192c0bbc9710ce605dc338447788ee25c224ac89f0a0a112a246c79906ee1dac4bb846d0609122e4d4896e8913160c2db879b02920c3a184c30713ba0c22241c9710d5a182c33c44818d5e1a9a23dc6af0d662612221c211088511ce6af83eb1ac1110e20d83e3084a110a237cd9f08de3682228c7c914161f1a10acdaf042a36c21d6c6a10cbe1a7a07ac037010a03d44b7809b08a211cc4b8803b004e009443783ad08621ccc0fc817312e61d1c4b788910a0a112a239c0250046009c01b803b006225c41b8847288a3114407a896f08b60f444b8444b889625ba23bc16d02de19ba239c45b07a323cc32083d088b7128c4378444889325bc282844888a71b5436981d688a303d44b7809b006e02144b8803b004e009444f886f077a15dc218873303f207ec0b989730e8e14142e8444d8f9e23dc3cd444b8ba2285c2e9444992de1cfc2ba85d0838f25cc22386ed038e10d64a5898487771b4436781d6875b1c842ba85b485fb15f42da40f581ea25c44798641120e236a07ac08501ea0eb40188025004602640f0800d13520bf44d389730c4a128c437840f03ae1ffc42d81e112e625c401c803b11e618940eb89710f321e6c0d587ad07c10bf613684a310de11120e6c9710f3607343d687af0cc6199c35141918c4a075a07ac3ad004a00ec04c8191010a25c401c802903c2003404b8973077603d44378217044a18944bc88f3081e075c3cc879b0ed206ac17e87ad07c3190447143bb806e02144b880310076009c011802513520dc643784350e420dc21d6c099010a025c4d483ad09460e9a1d6c3e1004a008c0138037007600c44b88085135200e443784350442025c4b987450132078447983ad10de25cc4b883bb0e521ccc39881f902fe1bdc376894b038e10dc3cd43bb90de25c42da884d0f361eb43d7839e875b008c04c8097135200940138037007600c44b8808507c221bc21a8225042e06444b980250046009c01b803b006225c4042803910de10d43a288f3075a1ca4399873103f205fc37b86ed1296071c21b879a875b00a4013803912e207844b98025004600dc01d8031010a21bc21a874511e600342d98423081e25e4479886f12e606743cc879b05fa075c367860b07761bda1d3c03910de25cc4b880310076008c012844502061d141108449075a1e6c1d386630cce09da224c447007200dc4378971007616cc0a788f307671e6c1d98422888f25cc37b8a2d0ddd11162bb84419122215221fc73302fa07e20c4c14f0312077221dc69f14461a821cfc39f0d3d10de3e687cf13090bf63b387ff0ed625dc42d839705aa0d6c1b2835d05fa0f0c1e2841b07ca260a21ac1fb04da10ce39984318b6a285c2d944298e660ce2213c9710846183c30a81d703ba1d8c3cc442392e219c4511866e87c300dc042897100760ef20e0c151061e07740e0879687830f1c4ee83c8877b1c841b843b383120c3a17cc2f912ed067630881d70ed21e620c8c0250132009c4b8819d032204c404b8973077a0d540fc83b3007225c401d8085072221bc312801903c2003424f840f03ae1ffc42d8853111e23cc0e643bd92e20f841de809712e60f043a28971026206440ce8099007200ec013802506aa07e4251886f074e23cc3cd43e191e619041e841cd8c4625c43cc879b0f9a1f3c18783e10e521cc40d58599130a251c3868929039a15ba207c8010da215f4291440787b6278c1ee44058fee222442d43e192e219c433e866e87a3241c46d43ad8cca19ac13b43a7875a0e9a1e0c13103220674013802506aa08021dec13103220674013802506aa0de21ddc14f061d)) (q (ReplayFast.packedGroup 6 0x1324265822b0462093c5ad823505520a840058119046e098459e8b2b167e2bac13580e515da2cb42cb8abe81cb2b1456c80e715da2bac5968b2b159a2b3c07285bf12dd039e5738ad515ca2bec58680e716450a861508af5055a03b458442a9855a03b41548b0d164a002c59f44cb845e2e12264cb87172d0ad61178b82849f0ad426482a7164a093c1548b0e89932cec1538b1f162a2c5c59c8b2d137a2caa153c24f16162c24135825384662bc2127c23305422bda119c2a70992132c1278253098e08ca265c23b1585132624e8ad2898f2a442848a92898b30fc0038c40898731e40028c7a898313044b78d2b071e34a2260cd29113e34aa25fcd7711ea35e2259cdc10446370a155cdc90012372a154c2a115f60aac24e823715ad0a8615484b304760a82259c49d15a912b6636897904ca31aa0dfc1bf12e5129e1cb834a83cb2fdc0f28bf8893b2b3425e8ace892b2cac59685f50be60772246c07b00dd120e276886f0f3111de12d8285047111be3b787a0886b21dc43a89848853000413c82410471103e2b984e109b10f463f9852d0a450ece351816f025207721d6c96f028e05442e9416f8d3e05bc351427385d209ca1d3c06b00c6069a1d0c8d9144e23821cfc96f0b1a1cfc2e840a186420284193439384c60f521a7c67312e10c5e4b785d5028617840ee41cd8306057c251821b03ed071e09e81be82eb05d403741b987ce0fa40ec40c1817a03040e9414392de17540a185d0836b20344bb41ab88ba0e8422c418983a20762081c83f108a077207ac97904b20f9c052c3df13820f6201dc885111e261201cc52d0b69009e4008392804b25c41e88025004e116a019c7ff10a500c62bb885c804b25c44798025004600c40528971004e041c4b78103134e25cc25a84b3097a00e401d801903c200340da84a3093e21bc3cd803301ea223c3d687af075a188c312830f066e075c3ff88530b3e073207ac033004e25bc0128023006202940838103134e25cc0da84a3007221bc25e803b03c2216c1d9885501ea167c0eb8625074d012e2be880110a500de6cf8da108de24fc4bb4033804600e401380a512de009401881070206269c25e8973096a06d401d84b3006625c44b984a310de078400687990f361eb43d7839f08ee1894187833703ae06ac1f04033806e009c012802300620294083896f0206269c4b984b50072012c01d800300520784251818910de216c1d98033081d06d64b88432831325e407cc42d086902964b888f3014900ce4b9862512e218ec2418033061e07743cf81b908a102960528027069e067207bc46d060502960f0803b0072009c4b88433014a06d4251886f1126216c1d9840e814b00e44b881e1004a008c01d8031006e009c07c812b086625bc08480a5004a008c01880f901ed02964b98745094621bc449844d0f36216c1d987cd061e03d40eb83bb0c76189413b86af00661cc40e3837114221bd2019c317088e04d40a185b2804f241c01180a5004a25c40188033020e141401389730e82062435686230c821aaa0c4c025004600c401980a5020e141401c897111e6009c4b98741006e21bc01d8429091a167c44881890891123601b8971004a008c01d8039014a00c4019810711e621bc24e85df0aee16ea245c5df031216ea224c30f0f3511165d78bc283432fdc0ea8bf8804f00dc01d8025004600c401980a5020e00e4437802712e206dc47981a10c8205da21fc89110b910d613182b8885321bc0d04107820e25ba213c81512ed103e07a81d6834315dc3cd85b70bbe0c3a07ac1a10f3102960198971007200c401d8023004a078407a8973014a103c47981b511e61d0444f8505033a0dfc1c1849510de15343cc81d70332241c3e0440f92e6188c4b886ad12de04ac08487450c8209da1d9c57d100221620dac9710d5a18ec3058674814b03d44b88039007602944b98741033a0e0c24a886f0a8e23cc24e40a592e223cc07a8027006200940118037007600cc4b9896f02121d14052803912e207841c48383071e21bc3cc844d0f361f341878297036a05142a18143026a16cc39487330e6210fc0fc837102fe1bd431281d703561ffc49041b583c200940138037007600e44b8886f0f361f342268973001a0cdc1d987290e661cc41b881f902fe1bcc3868985121606d21d9c79912e60c5c22384ad0c4a075c0cc89070f810dc64a38434866f14942074317829e052c2d9429790de122a0dac963086e1e6a095c96f0442042207ecd8b0422363207ac025004e25c40db8033007200c401d802303c203d44b8800301ee03f44b888f312e2227c282873f0aea062431e817710de127207ec8f3113e0674042897108460e0c4f7886f084e1e644bb80fd01e6185430c844902560934254817308da0a5418281a70a7a0c5c0da84c70ab20a5a07ec86f01fa127207ac971004e009407a83370e6605a42144337804a008c018803301ee00dc01d886f086106de390873302d210a20cec86f088903f644f8135094e03f42544189826a05242ee4169939e07e207bc96f0436042207ac971006e00ec1de409b99fe0cdc680409983ba1dbc40a4033813200cc0138025006e00ec07a89710072012c00181e101360094013803912e200dc01d809911e606da04dc8f310de1e6c3e68971089a25cc04d84a90e8a12f407b87290e66) (ReplayFast.packedGroup 6 0x9f406185d4874b0e8c1d2423f847e08e22f2c25f0471178e39e89728763090c11c43af87620ebc0e945e181060c0a2edc0d10bb30e0c1ad45d78c9623cc46c40a5814a25e22aec09500ee15722eac03d02ba00d22e9c28d051e074a2e8c08312ed173e45c88bb03ad17366848d0b013633cc66e8ce28b9725dc43281b48b93078c0d1431192f20f9423a83de844721b4111872d0621170e4bc8485027a0f522e0cce119e916fe6708cf08b7b330466a45b1992e32b215ecc9719650a7e14f82bc8b5f2ff460844c597fa305a15bc2b717cd130e5e88be6897f2f445f644b3971a2e8a256cb8d173912761c784c518250e3e16384c317fd0b1e15b84bf17d10ade15b84b317a50ade15b84ad17890ade11782c7176108be11782b7173d08be07e822f171d01be0f480bd00f20614037433783d2150c19b42cd914e1dea157c95b0bfd08ce11982cc84d308cc58d8269093a2cca07ec233055e0e3c58e403781fa00da263c4c7006d16b66ae8d668b57356c6b345a99a8a35422d3cd451a9d168668d82d08b3f33ec687459d99fa34322cdccfb1a19166666d8cec8b2f32e46664589997633322b9ccbb199d15be1658ca284cf3074133456d983e099a2b5cbf5181115a65f98c088acf2fd4605456597962f72005c00b17750b3658d82ae84670b341198af2859b2bbc58342ab9b720aaa162cdb705550ad66dc8dbc853b36dc6de40bb81762e92005c0bb00162e9a127c29d172102ee2b282b5059a0b1405d824f16b1159614e8b9489eb0a745c942ab9b760aaa10acdad042900de6cd803689a7365c27a40fd9aea03f2263cd7301f90b4e6b882d2898335bc16942d19a4e0b42167cd25059d12e669184b9098234b225cc4b91a6d0b2e63482ca8593319c16442bf98ca0afa15ecc610579099e6178266856330b415842a598560a9214fcc27053d13165fd84c397ca12fe5e784b3978212b65d682c797360ade1178b8a855f2cc4134422f893a08bc16382b716a62cbc157422f845e2df224ecb19071f2bbc581423b950608ea170ca8104750aae17082ab0966371a155c2ab1b9d0b86170838f096637121c7c2ab1b9903f607e8d89097e35fa07ec0fd1b250b4e1698d87097e35f2169c0fd1b210b4616884c11a610b4625c8d3a859f0b3c2608d2e859f12e469c42cb85960b3c2568c76859f130c64242cb990e3242164c2c9059612b463a42cb8986320a164cc87191d0afe15f82c9095a31ca164c4c319010afe6438c8c857b0af415f84ad18e10afe2618c7e857b321c645426784ce0af42698c3c857b131462542b185a60ac42698c3a8563131462442a585a20a942698c38854b1314623429f859e0a7c2698c36853f1314622429d853a0b2c05d8b57057d0a761178b8084d309a416482bd05622d52134c22f16fd08ee152849d04760a7c134829d098d05d644f838f12dd02460f4809102e9148e0f485290a45158e111895e8ac307a403b806e88ef000423b43d183d20f42207c1e1081d157e0f4809500dd15760f481748ab707cc41e88b0824f07ac0a9813b024d00e62bd80388673082419c4329864e278c194448d819207a404982db02f612322acc32b13520c922abc5b7141e16f2252c8531436216a210c1f9138a07f21b4c3690446108424884a480131d24004890b113a258a058c1ed01610f561ea89788aab1bd44b945518de225ca2a7c6f312e5001e00387548a8b19e44b84303860625da29ec0010ec10846108890e8a77088c252453983da15ba298c81312ed149640789768473000411c4521902225da28fc1eb024d0c061808976860b0c144bb4307860e25da185c30b12ed0e560f983948a3b07a4037403583c200d21ebc3d712f10f7e1ef897887bb0f744bc43db87b625e2032c00300c9146e0f58608838b07144b945198cea25c228bc67712e1145633889708a27088c4af4101820225ba07fc0ff12dd14462eb896e89e707a429144f18ba225ba1f8c5d312dd0fb62ea896e85670fb41f88982854f25c432088f30ce9094e278897081770acc05d8b3501da2cac5968b370bce25bc58b8b1b160a094c57580d315d90476575859115d902ee27982a7162e2c5408e82a7162a13cc05d8253160e2bbc152849d04760a7c13484c7053a2a044cb8a82823b2c04582811d04a502ee57580bb15d9143e0b9821b04051436434858310a5142e142828b03a5141e06780cb03a508a64b78229009a03fa280cba90d6a2eaa1d2c3a503a512ae004849909550416082896e89b3078428184d889ef20f44208984898f131c54a42a7854e2c7a01bc0371b4913d601b8da289e70a9c590423b84762b0224ec49d15a113a606a817b09bd06b60d489bf03590b0e65e82c3197d137e0f482e3091913765fb870117f1135e67f88371a01135601781d889a730cc10f8c3089a330146038bf717f22fac4e98be2899f32f43e98cbe899b1bb44b944cb91a6248a264c26307bd11be4bb82d506c60c2a1ecc30f08de07721c9c13d0e7625ca199c371130a24c4492432f920e235a156c24b08da0f0a154c24707ce0f1a150c4e50f31089e323864d03ad087e10f822712e61d1c4b7426b8aa61742130c65b0cba075a11bc3d912f108d621c83928463078426c422b8cae19440eb41198fda1fa40eb410992de09b44d4810881cf0ccc197898281cb215451a88508017))) (q (q (ReplayFast.packedGroup 6 0x1c763f5871c8bcb0eac2f2479f83a6030401a44e18a0618fc27082308f3b05d4448802e8f2f118c33b81dc89b318fc26c479590de13b42db47938fd61e4643488528f1f18fc20741c792e612140e3478d81921e2a2e8c085077a21942e8478b812614723c4c0b3016a074a3c3c7631a951e164ec83068f0725e421783d48b2b25e421783dc8b2716542c981d68efb25dc124830a8ef703fc4d78100867f25344954325864e277c192430b92ee0c2c4d083048007000c19f81d88ef304b40d2477790de214a3b9c8f311c51dc610f873b12e6025c0df43bd89da0ef2136c26d00b203fa0e1c76d005e02840ec41218f4204840e181dc8edb25bc086808d02091ce639c869c8ed70b54062837f0ded1da61c4871b812e0c820d4c86f10a902260d28089035119760a082368c2314141f645a18222044c4c1456f85ae097c11f40a3814607622b2c73f0c21066e20f82ac80cf019c02f81a2832f066c0cb83c2860713fc2fb430192ee020c180846d13da0c0a27ac71b0b4112e638d84b889df13bc27a429f8cb60a7a15fc65b057d0b2632d82c8856f196c2b7424f89de093a05dc4ef017508ee277823b056d0b1e277823b058d1276277823b09390e3e11d84ef071e304207ec4ef047603f2076c4ef047603b2263c00b0ac90b8617084c6806f0b8401b42d385c20b4a260c2e1098116a632e85a88b4f19742d342cf8e360b3a168c71b1a3a0b423b2c65d1a811d8e32e8d428ec315ec2bf81d6849b1ddc12689768ebf15ec2bf8254827b04f428f475d84360ce23adc40311ea236a3acc587100221423abc1d304e6097c19047558e3e1d2a0a9c15302ae074a3a9c97704960d8c16a83028ea325dc0eb87490ece06d23a7c15f02c2074a3a6c1a118091d2e39f86550e31099613289788a4b149451785208e931fc43f981d68e8f25bc05c8104861325dc16a831d06110d0619d834113050c064bb808308da0c02210c20908411d1659685e716551a564bb8cdf01361a523a1c159043207fa39ec72b0a291cde10d80b703f908be11d84ef045e1404222472f90d2160442947259112217217fc77705fe02140da471d90ca214a38bc21904010b0e1618cb11926326a388c21509a612bc38b400b89de2e1c388800a8cbb34f44608d3e89df2d3c0988b5085c3241c6c1423b847613bc170465b8cb619744bb471b9a42220468f47179b7e0aaa388c24f01751c3e2c3854d09e51c2621684188e0f162c27e85f68e0b25e41318703885a0f52022c045004a00d211ac23512f110f621e842f11b50dee1bd835a8e0321c41b384a48dff1f140b7830e8df7075c115858b09fa08c22acc2590662156237cc04d12de224237bc36706b51bd6131837f06551bce2c3858b03ad193e3278976854f25c43588641054d1bc648387c089f32534243832a85ef25cc2a382f6862f25bc0ee84f9062d1bbe483850504560eca288c96f0bbe151c2884043804a010c01a46ed885e1062323c37f120e191a371c8f307c11b8646a89208dbf056436ec22109510976121825c8d43241c28287c0837b1e6c0de879884bb097411c444b92de154c225417182e21a8236dc1b9080d1b662f585e913091b5e35686230d511ae6356862304ed1936187864c8c9319243d046b78836260a31ac2190c691a3e4bc84850d1d1aae35681dc8d3b1abc351468f84ca1a3a09ac149026a0fc234dcd551ac51a5e4bc813707d2101a231cbf70e162fe21bec62f08c60df234acce304d333cc68242338a9a1332076c23301da09a2349cc9b19611a464bb807f066a0c221a2ccff068a340217cc7d105f11a3e31782368d1b23cc4b8468b8c621462344cba90d722eaa343c48708f22492342cbcd17a91a0e4b986230d4e062c258468192e6188c2aa818b0d4d19fe22f84588cfb1f4431446798706182e08380a105dd156e113860a829f053c38284370ab6261233bcbf70e1e2fe233ac14104ca199a081ccff020634020a3c147026a1482339c8cd1245052e0ad814b0a4119c62a78171099919be47988d8829b109c0a681b48cd7097c1ea453d8ece14f21f5c217044a18ba108c3eb0421199e4bc847507ca08da332c183030a074a331c17902f6074a330c7c314661f1232fc4f90f8510ce47984328cbb316c1268c5c8cb7316c3bb8c5c8c5f0f943174659841a081c4c1460b8c16146a321c64312f1193e3b787a10386109a326c1dd07b21dbc324ca050f3d191e0ba83830f861916282896e8c87097c052463992de088407f463799ee342231ac15903ed18ce18781dd0efe1f22153c2a70c6328741a7462f87c6260a316c21b12dd18ae31d863f03ad189e5ea8bea85f30be451986268c5313ac30f462789f6241c3e2461f91e6186e3cd8a2f0f390be627d89070f850bde37e854e825313ac3cd8129069d04863cc81210f4102664bb82f905ee14d404c461992de177c2a485108c2f21e427685370e5616d2306c7210c19030e4b780d1043603fa05fc0bf0186074a309c4bd012613c2308c71d0c1b18f438c460982be058413945dd8a8e177c2ee460789c608c2302c6530c9e075a301c4bd012e13c2300c38301720d6a2ffc9030d661a8a2fec21904050ece3e087c303760eca2fcc6490c8a075a2fbc4e5046117c61ce839b03a5157617680bf0ab917be32a890711ad176628385d88bdb1c7432587188bab) (ReplayFast.packedGroup 6 0x25c435884e7069d14461698710868b04c428f43178a220c5a118c03b10b9000e67f8d01068a000c08141df97ee077c5fc418b84c208c40eb4171831605c232bc8790ea1010601280408c0f195c30344e38b02138c2da44d381363372257c4d3095d1d362bb888d10b116f63f1888d101108be23889390785034e3a680d3045d166640c85bc898f20642cc44bb903212ea11dc0d30e9a08ea163c0d30e9a0b1a24ec0d30e9a12721c7c0d30e9a0e3a076c0d301d911163a68444842b1d34263400b8e9a002c5e58bde83c7078c10a44af83c612ba454c81919ad229e3a68bc8914b1d345e348a390323362450c47108be248a020c0410069227e2c187188e23078c01b8710913b06845f0489b863a25da3c1c4850f05225e28281430765076e0ed8982912b141448386a2898b1314152489382ea2234191488b825a209a308c96f11221842443c4eb03b9220e0a1883690071fac40147cb994e1f2a0f1c9791b4e121c6d441df83c6077c0ec474d977a05fc5df43cb92e62f8c5f7874c878f0f2c4df83c68bf7046c2fd487f8f0e355a43ec21b0fb207f243dc5af053d01be04a82db00dd21d62c084e090c70dcc43145458946151208ec74912ed03f607e80d395d62bb408e80d312dd21ce3b28cb490db074c04a83208e8b04bc0d340fd81fa03b43a28b1690d725dc432842690c725dc12583008553091c15489bf0795201639788048c0f140c303484192de086c420486183b209241a5471b890a1c6a303c5810c0d1da613184850ed1217e19a808d0651215e04b85588eef1644437858510ba03443bb4847854a300460a4843920e204c4b845a985ae074a2acc32113da0c8a080c31d0ab20c9c04681d880ab015408042a58b520a9214fc5a9053d0ac62d482b08adb16a42b642678b52099a420c96f07060b5404b8329005e0c722a8c5770aa120ee2bb886f10b9060e0e3818312e5094612882389073033c0268034906f22441d9481d90de012c40e8852906b05f410481fe906725bc3f7c0970f910b7616e87ef12ed0176195805d064120c61b182d506b520be16a82dd10a50d0e3f58342901f03ac0708505101d06060c082f301261582342c12f07d20f22268cc0509a21374342482b861e0f64275861a88b3117c23c82eb02fa1162413c46d03491f6e27e857e8e8713ec3ed45458e8626c431a45178a8a281428b46a9843e1aa2412c4fb0d621a8a2b2c6c30ac9208e03e80e2837f25cc10d81c500e206fa03ac9790e0610b403a83de9043022c1e547038e0625e23c1c979027e1e0a40fc86509491b1636286c703ad20762c082548ec722cc3b145a998461ccc61040bb8b5202ec40d8ba0817702ec5db481b97522eac4e48b989033334c66882dd0fde25da2bfc57f0c0d178e10f8203095205cc2f1481786b60db41b08982902b14b4279481391c2289446b44398946056410143d792de0e0c017423592f208d421c826313ee0f5a0b4c16903f51e4608c8790902316440138850901f08ac34f44d79a0a341c26b8cef0b7d203648383e09017082406081f88fbf1f740ba89ef0f6d1f7616e87eb12ed103e063840e8f8f082406281f88f5705243ee444b92de226422547638fd615aa38bc0d10dbd103e113840e8e1b2fdc0ef8bf883ff07e44da81fe8ad724e42d345678ad6159c5fb8bf917de2f8c4e98be08cb716140fb45b790ca1fac42e41498b6e05242da45a7924628b449444f582b21c5a093c12d024d053e386814e89ab25bc13983830142135225cc4f509710b4616884b8857f0b442d342a5854a0afa2d4c0bb177112e63b185a8859712e46818d1485930b2432d82cb19491e3e1648ca08ecb0b2464f44b989721d92167cd19059d1d5606a87de8af3034c2bc896e8b23034c2c8896e8e671ccc4b8458f81a6163c4b747078a16074c1d287aa8aeb15d43aa45fd8946082406281590bf9097614182df04b90cfe3f3833e8c7f0bac3e345e192ee11b42f0456f8c7e1c1a1d8c39b04be0ec213dc27b075615ba2afc4fd0f1d136627284d888ef0e8c16b824308ed14962928976830b061406a82ed0abd10a61cd82e904be10a214ac08505290a6e126829a896713bc259480990d215dc42b41c9839225ca080c96f020e26d4080480791e606f2402c04b04a9200e49e89248ffb160c3fdc73b0d9a18323fccd17059d0d1e45f83468feb141434f47f180a200d23f4c20b040a260a3f2c25512411f8647984ed0f311f7e06b81d28fbb06f40ee46ef8d421e0437747db8d621a920e4c21b0391136e4a18512867f24f4360833e825704ac4b7423189b608c2095c04d025504164b7821b01a20e1408247d9819203340e947d792de04144cc81068f9f13d42d346cb90d2215a2ddcd050eca344c25c45b98b7228042dd46ab8d621aaa364c6cb0d92075a3e6c89110a11f2e65e89eb197d1f0e44885050f8513c64b7889109e11546448886910b9153e2a78a210aa11f264b7821b02091f1e16c89770fde14323dfc97109da1ccc28a473d92e213b439e47bb8aa2284c2aa4777912225ba2c2c5850eed0a261448a1908091ede42d8a1910a106260e7818888c3118422c47b58d5a188c353479f82c20034140803d0f3d1ece2368249094d0ace088811305660bba35bc41d0d6d134660384d117c22faa23ec2d908fa06aa3d5c25b05ae0ec23d2c0cd0069)) (q (ReplayFast.packedGroup 6 0x1c6c4bc4163922a25bc06c828f051a21340b1821b012e19944b887fb038e25e20b1c91512de0a3c146866506a2174c3ed808501b225c42ae83bc81b32454147828d0cca0a1c1a6835706a20d644bc80d9122a0a1c4638577122a14144bc848506b20d5c147828d0cca18d41a6835104ca0734204841102be058c3a783d507a625c40c281410efe02142ae886f09da16e421885df12261aac35441cd84ca22442828665120a07dc10f860309e103664b781cd012e086c3ed890510fa1f241b48085081210444b8873301b2017c43784ed0b6616d42f9884d124e25e418781ef03b20964491492788a209940dc83da924706e41ed491d84b208da48dc25902720bba414c0271075180e3018829064124561c5897086d325bc04b83d68417082c1b440f792ee092c07b49138e661c840fe490f920e1dca47bc38511ed14466b18d950a210f6e4bc83df13860f6a24dc97111e613b424d473d92e2089c479873c92170d941ae862e8a2b25c439084ed0a2924264bb824b0bc11cf6307873c8ab718842ad457f84c215fa482c21b120719940fb40e59122039203cc0790f1919be325866e920305d41c1885488c7109421585a083cb0794231887a91ab25e4131807486970764123834a91070954479880c864f05d444483268f13021404183bc87fb25e40ec81b911a900d61fe80348f0b25bc3c481d3009a0422286c7eb0a19182e305896e8bef25bc086888289a3024c28e405980d2016419343cb92ee1e14182406b97aa0f2c5f884d080c301ac0308304866b075c37985f681630cd4046810d016123ee4b787410aee13c628284f0865b121419648f984e61c6a47bc96f03a6141c027826c875725e412f83ab08b123be3f58922873f12f404b839e8faf25bc08687d691d7074c2e98838807321e401c48a39926228a470c53311c123a628089708bb31b3449041ff82620d520cfc2d50bb100c643787f70061064e0cf819303fd1cde10481730e6d23960a0826507a9229647d88a491c321e427685b2904304bc1f483c48923095445542ab8e7e1832107c41d0922083c15543f789da0d3a1fac3f507ee16822e4c821078502d605a803488d701f42e4436988d60da2141c2e90505237e25d859a8e4714b42dc45138e46144a469c8d302411466358851882db05b428c48dd927a0262465c8791195235e43c84ed0f31173e49c85ce8b2b25e409f859490ef056425184188a2721dc49a85128117022c0d1469b92f2354c239869a82ab05740aa439582260e5246ac1370b29234e51a82a10231232e276803882ab05540e945d580a21752453c37f06b5070e1c181c28c0b300415844c78c0a20fa225c765089508ee66484c683cb079411d84dd10f522963ba879885070a0c11c48a3994e133c2cc436186c218ba405c73b0caa2272039c07303a51f36331880a8c8b191427845cf8b9e169a155c4690f99078e0f182aa8b971d9c2e5489d8e3e227a441c08d020d21162828142907f140c2bf4427875a04d42924121829a0484213417182e215523edc28d0f16174a21fc58d087d0b3e68282ce823f047c167446388c61252330c96f0e7e224444144fb8f1e32d2162c30f0c6613ec330429d853a0b120dac52d03691e7e07684ac889732d4163ccc90f050a7e4b785050e82112a0f2cbcd058e21ec44e829e83b72fdc5fc81e503b51c3e056870e824f0e740bc81268adb0044007879e859315b4164426784ce0b2215bc56d056d0ad613382b683c7078c15a429d83c60a72263c8a3098d1ece4518ce88f07228c67340bb8176229a158cc1b05611d865da88a4890f121c4bc46bf908a25da34ac83f12ed15463f5855088b31e0c4bc4399873211622fec6530fb515962c68564881f02b420744d3866a121416a837f011e098c1964407804200743d943b182e617f20c0c7ed0d7d02ce059818084bb0e6c12e438f880e25e214cc2d70761062e0988298823f134c34a40918ec2047c0c5408780f60242039c08700e50a7e1c7829e8e331cec35d8718898b300426248c98afa16040eb44bf91121eda222c445097d2236432885a80632234018426984d20b3a454ccc711511c4632a8710918f2244350486b861e1f0a407c741101d046e596811b165520fe3b7883f10d51c3e070870e908b14d442285248b5f16bc14f477b8ef625ba2d7c8ad0b5d11662508458918b32c43c848c3842e198c10148bb809a09ca407c625101d22e644886f30b6d22de60c82b090db0d04191479797662292344c6890f2d0f4e139886c879b0f4c1e683c68ad722cc2b546bf8a5e1afa3c8ccc51151150e2c8871c8a47150c291470f8afa1e4235fc6bf0e1d1d7605b875c8f17141c3c548b5888a2f5a458c0a1031122be39f87f4915b111426146dd998a22a4671432b83be00143cb42a599e616ea051cc15054901ce039851c80bb0cac02e80a2837f025c0df425b812e08a211cc25b0471127624e829e89af034436e44d399ca33cc26b84d31a091f5e04687d69157192c3b9477b812e1dea287c0b70412143a3e6c36d0a7516662d885988ddf031405b85910f9a25ba35ec6bd0d7e075a327c77b12dd15c632781dc8a9325bc2828a17113215242b886ee8a9315241f84859825a147a40cc21b01a207da08bc117067602c2404c92f1249146e312851a8ea325c427688f302ed1c4639d871889cf) (ReplayFast.packedGroup 6 0x1d842ca8b890f3d085610a858e8d7b332c3c146a999961eca30accc90f65137e3c78cb6893b1d9424e42b198060ac2051cc030145130e26f8bd88017137c00540bb81762f62259c0bb0015034e06984c281fb03f425944ef81fa13ba076c0ed096503ce07986148a0f1b143ae40738a0e01ca22ec57708b918ee2518609114d07360e68976823b02b408e451b8d7a146a271c8bf09c507ae1cb81ea869318ec1a445a18aee1682329c2870dc90e4e4b98097039104ee09d83928573161c15c421d85aa0872138c2710d51027e16c809e871b08941c644118ca625ba192c0eb082101e616d807881971fdc19240878196021a33dc0cd05020584020462d85da1c4a067c0cf0c5911564608454873f031c1cf413d827a25ba2e5c9770ade04642e581d68c2b1aac30a867a8f17009c32f458f8ace163c13347818c821dfe47988d884ff00f40ab827f10711dee07684ee8eef0ba4300440f89fe103a11ac13f04691da64b98be109ba0d523aec2550a35095e4bc839704ad1d662c2838e85c721bc2c18056810f0b8c04345178a2e25c239ec73d12ed1d2e18786488e7b0cc43be47278c9225c210ec3670439001e393800680fb008400c8209031201f40b981ac869f0d3c09888f507851cde05b86de8e4709541a1471b89da052223ec49f08f9183e041882680e709cc039451b83ae183c28d45b18f2222a43e585b086e725dc1b989088e2f25bc2c3854d0c8903261d4849f01911c4e00a80130f151c2e1468298846f25e409c83e9046d03260be80c88ddb128c3e346e589461daa365c82514421d0a1a4c6250691075638581d512e5032616c80c88cc309944634651849a1e622b0c6630ac1193e4a388088bd7128c38b45dd821a208a2d0c7410a0a22442ee4595973214041f9458f80d622da29cc5eb0a711626173814b0d551616212842b130515ce44887588abf21bc025452782ea224432742b99002149a0e6c31d039a076202ac05505710e4e0a083930d3d017602e83de89c71944471425792f2095c1f383da895b1fdc3ee8768893b15cc2c487cb1969118607e84ac88bb14143a088910bba0eca052c2ef0566096405243f7918e241c0dd87c287e72e843cb43ef90d215f439141bf837e25ca10ec0c30c01084e109821d13050db60ce8b1686c30db41b0439d8b2a0f6c11b81410739088e111843687db25bc1c187ee873b24343fa439b8d461b943524359855206221abc4ed100d09d648388da825325c4479812883ff09d40ff435597de30121a2c8f307ed0b7608d832a855715e42c28a39035109ae25e88fa84c3329c26788c484a325bc3a0826a825321bc276875102521eaa0f8c9070fe9079e5e681a1093906963f586ca819311e4230405790aa28e4429402d805a03244bc839b073a1f643aa86d312de0944064802d12f21b0c1cd839d0b1e1d543c9897703e2079c02b81a484a317c40f08811112107d60138776819300b40fa896f019a03242f8897883eb163c1ab874a827b1414330408590f20dda016c13d03e2163c0f38359005a04f41ac81f10b1e079c38e8977081206943c48970805b25bc05b802d0e2621bc2c286c30e3a1b4c4bb8027010a0692016c13d06b2163c0f881e70f2625dc01681a50f1225c2042c08509c5027e22e830c805b25e409e83590b0a163c0d48a3905ba05d4437803300960984064802d03ea07c444e825103a6027c38d834d12e509461c9834506a907fe20f870883d7107c376413d83fe25bc09e89770eee1ffc400897905321f640f583ec83ff102409e897703e2079c4b88789034b11b40ff81a4847b08f4128413d92e204f44b780d10a8504f60fa81f10b1e1e4c06b80d50556157c3fd845312e600040e98979025a04f2159c2b307de0fcc2d043ed86a2075a092c14307da04940ee466b8cd625e228dc62b0a351c464bc842507c60f6a36dc6f310a91aee43189768d53090411c430d88f20c320a2c555028a13321d6c96f0a0a0eb2211c13108451a2e33187c68cdf139445244f392e2221c337411d810a020c08e84f28cef1ffc400822711b114ee106853a8cdf25c432086ab0d15197e448883a861325dc1b383088ca7086c3bd4635843e1cec0fd462d851e01021ebc96f01260f5a1fec979072e10bc34b896f01ea0ff41778047808e0422301c27d10ed0e361c684aa8bfb1ad413b45f38fa2197a2efc2650f81170e4bc83970db511560bf84548b73082433182008b6b0b5437b445588aa24822d9c737138e1d722bfc76f0f4515d612a866e87a712141e94541912216da293c5270a8213ca2adc97904c6170a069c0d312e1071e13181c6864b007c00c87dd0fd6226c192454f8d0a276c41045138d9a1c42278c1a10cee25ca07fc5090a0a18b407f41ab893e06aa26fc0bb170e093a263c8d312ed081610288c2886323dc4b7441181c2156a0aac15511d504a6094897088131b0c2ba43cb81d61cf21cfc0ad0afd0d5e390897086a3194c41f434d8d76202a058c54f12e501fe03f80b084b723f428941cd81020f2a0e3c4850645058e12d896e81b322c40e540c386b22454146828f0cca03640618505112216341cf85b712ee058c0f584df0ba5058e2fe88288187036448a8287069a0d441ac896f012e030c284890702c61f040e3886f0b0621742db880112ee131c01381eb010e174a0e3c2650f02)))) (q (q (q (ReplayFast.packedGroup 6 0xde609f8420835725dc0be8979013e12840d5891f103906ae4bb897908f205f40d58780867b02dc1bc426f84de077218fc48707a90c0e2c5830282cf089c27f833482cb219c39684da82c704fc4b78221016e058c104831e82c725bc0b280b302ae123c24b897908f20ebc0b14165827e25bc11080b70679058e4bc896f044202dc0a9825f0c86058c0b2816707a911662df82ca85c31f3c170413f827e0c9a170c63705c110c66a484308897329c267859684c3324c13042e18b561fe4170887f03c63594225429d8b5621fc1708d65053a112e260837c85973414165443f8f0e16b2218c7871ab110ae67c8d0a883b12cc2b443d38966159a005c00b0acd0b866ca82e0806f365401b437d9b2a12ba053c0a706f9017602e8978822b0b5416140f3822a03ca08ec0e102390b7e21583d28517190448741ff872e07fa114c493045108fe16f823e808b0a2c02244098fda1e0a15cc6c7057108de11b81a4868b0d144b843b9872e0ed621783b4874f0774187862886eb12ec2ce434199260d02159c5f30c65098664d826119c5058e1598108827f058c09f839712f10af64378855057a1e7418e413f8b0604fc0b183b900322244282845904ca241c3e04229883a119c1ba853a827f0ee44b7809702c60064361802d12f20eac22c8485027e09944b8864b0bda0e9c3b886f1045219921e9c47f09550f462c1864b02510ee64b985830e3e0ee21dac41f0c050e7e479834c872b0b5406186f6845305d4114438d9926329c267844a80bb076412c805c869b2194415434199360982176c3410729015e67785cd00ae33da163ccef0b3e166c67b809b19ba018a02bc61500ae1aa2153cb2d0bea2caa0d2cca709f60b1a0b1c409071a058c400839f06b1058e3618655113a25e40d2834d090a25bc04b82ed0ab2097c09f802d0ee2058c33241a5834a15444bb41a592ee24f41c686c3054e06941da88ee87970e7c2ba43b98caa1c621a6c34d12e50a9e2c1897710d21fac42941a592de1d7c45f89790d8625dc49e85370a1a0694016839f0cae1d240f483d10d0e12f4153804d024e1d5a1dac39912f10e9e34c889c871b1b0c34c871f0caa227a1c3cbf903aa2fda163c4cf058d0cfe0138852817f0d9c05f8287114d0cee0a281dc865b16c467143278b06061a100c9770fce080213cc64b11e6236a11fc279047d08de27d823680c7326c0314321916a1112031c4df00c50bb60ba83830f6d0b6e47a875c858709f41b185da857b0c9c0d442a7897a18e20d2c17507060692149c86f004e10fa0c3c7f7030d0a160dc876084af25cc5f181a10b5d08de16382c30d7908d60d08846842713ac15340998fc60262106c68510c1080646e897683ef25e421785c2839f249424383fc83931da45e6806a838f25c447984e680a7142402941ab85b206aa052c0a512f106d62f08976830f21bc3924185993a0af204ec2db0b51022e04e808a822f08044e381fc820b03f42ca8b888197098c242838910ad02560e985f1025a0ab2047c5010f3e22b203ec1cf0e8901a65cc858e80c70b1c35e80578f9632c2017c96f012e00ba027c96f009e0a4a02ac9770fe606d2018c21f0e7e07da00cc97904c610b403183970f2200640dc8055033a128c2428705028208d42ad8057120e07c4457821f0062100c1db82830eaa0114481403180d225e4131842d072e1e4400c81b900c601540ce84a3083205841bf855b08ee00c41e9406992ee25e4131842d072e1e4400c81b900c6154402ac96f0712012404b8054808b0584022406392f20e5c1318019085a1e440dc855b050a142c143809500c601a40ba807c80d325e42428263085a0e5c2ad8791003206e414282870a16025403180950aee21bc034871d12ed01f62bb886f10a901a62ac87f70e99018e4b7838904361f64017405f830e11f202bc64112e1006600c837f011e25e41318057030a0bb4031832c80af00644bc842d072e156c13187910946030c02b8419076e0a0c1bf808f03a6078402f801912f210b41cb855b04c61e4425180c300ae10641db82830eaa032c0ff83b9076a23d44b8808f00d20cec082811712f212142168263072e0c44388807d041a15940b44117822e25c42768617010a15f41e581d6822f05cc1d3405f838e00c44b7821b0861015e00c8979090a0dfc04782630c120c8419680690062041200cc0cb04261f8c43488050b7a25bc1c4808f12f210b413183970622095c3888485071a05cc02b80190311015e08b805f0f92164402b4117822e072419f82368427032c0478979042625bc1c481c700d21f242c88792846f1fa40d6421381961fac40f420d841a196410983870955032e0478979090a098c4bb84d30bde25e44bb84d3072e1214131823700320c74047889301961eda2f7c96f07120a242ac41c5842607121acc2550bdd07460e881b906b10c2e4bb846d05ae090c18588210639011e4b7810f008d1d861cb83c681fb03f43cb8761103611823d5c445108e028c3d1c1a10ec917861b385e08f2325e421683da8f1f20ac32688cf0d95014e029869e89ef13dc35542c591120b123c1c57d10291d965f088ac8ebb13b4437879a8e2705d41c188508dcb0f244ed83c48d8b25cc5f181a117d6181211ac23512f1195e32b8976827b25bc2c6813c81db03b43cb876110361e7a2c7c77b1742) (ReplayFast.packedGroup 6 0x13b4441875d0afa14b41f7885d0252223c3d787290e6210dc0ad892f038214920cbc97110f213b44798751038e108c0c5853311c205442928531049a08ba0c5c30f0afe077208fc11f086625c208fc97900be047c2a8896e823f062c08f81fb12e1062e0c581fb12e1062e02f819f0946017c068818b0952087c10d8973032e25c20cfc55112dd065e43a88790cfa220c19b8196806f351c2398036832f190435c864c82db23cc46b41318b0621d4229860c823f0b5425182c28013252c004411588f609da02fc05f12e2041648388b311da0f82080c89712dd025644889070c0e203c414407d892a034a02fc115012a017c4b8807d12f225c431e8977072e066c09888f30a2903564bb846d0f121d4a03ec63d0daa160c19784e104a9017e4bc8115012a1b544b8886f0b061b344b981a1179a2c040828bd517c62fac5cc8b8708c2140445684c5068225dc236817f0f1201f466f84ef017601ac362838d064e33bc04d863706a21b4c19f82d5052625bc4808b1706b2324c1e982c9089612ec24281010236079c451805e812b02542198970812b25c404a84a303f502564b8811f012a03540fd4095823e02540cb8978812b25c408f897312f202540df81e4823f0db408f84a303f625c208fc11f02da25c208fc971022a067c5e68b01020a2f545cc8b8708c230344b885010f56337c27780bb042a01ac45b844b0976047c4bc419f92e61b44303888281ab03444b7850512ee035c06a841f074a0ab4483812d0eaa08fc44885de822b04544b8816d90ea241c47984e303e9056e356816d0d4904564b8838b12e2045425181fa822b045448389710c8223cc46d4115822a056c4bc819792e207ec4bb824b083e1d841f183e5072e05cc4b8846d04fa0d8c1058197033e25c20cbc75308de0b54418848506f602540cb83150389025620f8977072e09ec156812d012a0a0417a809d0cc601ec246826b0a3902564838641012a25bc28287410b4222441d9409592ee09ec125841f0ec2101c1cb846d0a9e12343a78095083219ec1e683cf094e073418e808d0fbe0c8a0f2c7f7097d04564b8897302b625dc0fd886f09da0454483896f112214143a08577091607920fdc8750abe220a0f2c86b0c4610ea0dfc29f022a25da0cfc7f710ea21bc441857d0e49056e4bc819f02b605cc4b88977064e12140f2821f0e7e1cec38a896f037e025c420886f105e0af20f2c351120e12442bd860c833f25c41be819f094621d42af8882833f337c5cc8b01170e11845e6810517aa25c4280844502b60684606884706fa13bc05d806b0c0a133c6538c9307a60adc2cb84bb023f337c1a08ce302e630341cb8c93071a25c42808977179a047c0b9839712e219040f2821f0952244c0cf41e592e21ae4479828b0c0e1d7412a8337061d047e12b88a30b8210ac02f81e5043e12a4489811e83cb0e5c0f28976823f13b423688f30806108c1e1824d10de1e6202fccdf19c617046a984731a8e25dc67782c70136017c08f85bf057e0c020f2c46d03ca100c444886f12e223cc320817309da0d5c3cc824d078604c4211824512261aac10d85490c3107964b88641120e12a40db821b0ea225bc2a48505044e22640a1419f89da11b4479840308460f0c126848282b7056c4b987fd12e1062e24681778e161d3a0adc37d120e25c437188bf02b6128c144881c82b7337c5e68b01020a2f54606837d12e214045cc8b8708c21eac48386e3117e22f45f088ad11e619042768c93194e13bc05d806b116e133c1e982b70b2e12ec0ad87330f7e05dc0c5861d059a07920adc90712e21b8c5c3897702b6105c0cf829912f1067e3a781e90c0e09520adccdf0682338c6498c9b12f211cc6a989070dc623044b986410d9614046538873181a2f846a3897717322c040fd863503f21ed40be817b02f2056c67782c700ae026c67982bf059e21fc6b282e11aaa352416585bf10de11744518357033d0a2643a80268193326c67782c700ae026c0648cf30f9e1fe418541e591e621bc24183570535067e58b81e482b725e4483897312ee0a244a6829f0ba6089410b88890c6605142a581410162056c3fb882d0532067c33a835d06ca242c3ac437d886625c21b6c43312e10ce648f881c86030b2c43f8300820b13bc082430b90fe16ec180cd651a923554170c43f0a210b4e1b6879e856733bc04d82e084ff0db43bd4167917a22fc0b38254844f2264159413f827e25e41cb88c10f0225c20f1c2490601058e1138772827f078c09f816304321fac21086ef0671073e297872282c7073c0b181e30fd624f44b9881d0b4d078e0e78979084225c409f81e3116622f445f881d1002009c11381e1060625bc05b8221008e0c2c2dc41e392e20a2a01bcd491aca1a6c01b82d306fa078a0e7c1cf027e031421082190671073e0b189730d8209fc49e8971018a1fac1a18347117a22e44b784770442073c219427f84fe25c44bb836711e60c04126848284ff119c45e88bf0d76108413f447792de0e0c3eb427f92f210a409f80c5117225bc110827f0b71119e09f897102c61aec49e87eb0686169c0bf89730a8a241c409442192e2056421942e18b360b821d7c1e906690a7616782bf05390de63a0864482c7058c4b841ab912215dc18b416386f2058c0d587eb094221a42524379835605f41bc80c50a85)) (q (ReplayFast.packedGroup 6 0x18c40c641238f3e048a0c6c18d12e1069e483897101921b8a0d0c56f0ae6220a0cfc74f03f1066e4b788911089065e4bc842d0991063627585188133219404c418792e61d0411941858e821ae20c1c56f030221941a4851b02da1d9c3a5416d927a14d415c85ca82cf16cc4b741658bee072c3b64157842625c20a9c73509010526677809b054904de5cc8971170e140416988ac81cb02dc2c880e512dd04a63a78168824f23a409141198d9204640eb400b8986002a091c321046a1d94051411b97c625cc0d0841c81fb133c07e40ab830a0cb2054c3210381029e05580a9014d03f611d859a81ef06ac4b740f386f225ba06ac1cd12e103364788164809f086c02780cc81a31abc35984f6819b0e0c4b980970436060c47c40cb803e006c4bc813703ed0326303855f04a9013e027896e812b13b439588f30c8203ca048ccef013618da01dc03b1241021e4598920807728fc4924033807600cc0828970807725c4437872b09da00ec43a8882810311fc35b403792f2354c23985ab006d01f64b9854b0dfa02c202bccef013609a201dc52b05f900e609681790a3d00ce0198971033a00e42518080807325c40198057007602040ce827d02b207ac4bc4033806601f402b897109da1c8404385d7093623cc45f88bd0ebe035443c80390aae0524048818a810f00ec02b803312f20e5c1da403380fa0a5c2af8971006609e43dc83ca8067015c20f807d0a1a25dc125846d0abe21bc2c1882f00660a5c442896f007625c427687210f120ef42fc87950e3603dc182829505220a8c29f82af010e25bc2e48129063a063409185fa810f12340ac83a5009a1e9203ec971007625bc03e85eb086501f64b881fa80af033402b855100ae021c22d897712f2015c0ce897109da00ec09385eb02b223cc38587550952087c10c8973081e21bc44885770f16065c0b381bd00fa0c5a043c05712e2020643788910aee21740cb8167012901f6367832480af033402b4073849a1f8202bc057086625c202bc96f007617ac02b87eb0f6e1c3c4b8820b02da046c3b387ad02c5015e02b843312e1015e02b897708da00ec4b7822112f2049c1cb842f02b2123434b841507fe0a6420387d903a6010402681d9063a020413687df060a1a34126848312e1015e6a98cdf12ee2c042778bcd00e6324c60682b512f200ec093896f08e6351c05d80871ad6032406884d7170e055c07e806b116e127425d80cb19de01641cc848d01362f840a9859b00fa097464d834109be015a065c03b12de0324043897109ae08b44bb848d02a600043bf8187117e2322064c0871ad6354c66f8977181a25e42398d471a2207940648b87160213bc5e6807319260ad44b780bb01fa01ac45b849d09760acc031838d00fa032c5f040c982fa027a043cd5319be25dc58084ef179a01cc6498c0d056a25e401d812712de11cc2678d470bd61b7c688857912e21f6443781a909da23cc444879b170e1ec41d58ca717c2021c2cb887300fa12ec1a08ce30191065e400865e823713b430f40d3883e0a12066c9710e420f4204ac8f30ced021e5e68b1701da2f545f08beb12e62c0427780bb00d625bc30282b1033e034a03ecbcd162e03b45ea8beb12de2c0403e8847014600140ef811b01a501f60768bd516022fac42380a3070e01f2027c0cd009d01ee12a85810f2501ce05d83d2807725c401d838a80bf1aac351403b92e200ec25181fa8077017c0e38019007625cc04a403b80be071c01d896f12f225c41cb84ed10de065c0b980cb043612b4479819b04ba0344043807300f61d3c0ff83d0833723cc276846d05c60aac32d89130806108c0cd86510785065e4b8896f0076071c02f819702be05840ad419792e61ff44b781c712f20e5c02f842d007607ec14380d1083212a41128217050e0e5c216826305aa176c188835d0d6d056e246870682530d3c28b407b82e6021c3a7881880e705cc23681b712261d3c03d84e90366069a01dc03b12f225c41cc81fa807725c40cb807312ee1fac02f820b0b4e24bc49a8641120e12dc3db88e700761ef439a869c80e701cc4bb812880e725dc2a8897900be25dc0e387eb050e25bc43481ff02c2057c20f81e7085218240fa817b0c5a01cc2ed847108d20d7c17f815a83eb0e5c2a7838502c2057c20f828703ce10a40bd8073057607d41a5420b8fd61c3c397825483eb012407c419792e6071c00c805e80af33bc6718057032d079e0b086090e9e0e9413841d18746090414141a7834e06b43998422839b190439486af0689072e10f8052838f10cc4b841c58d020cea08cc1190a45070630287a3056102862c1860c80bf028402f89710e420d444658882837f241c32086ca81ff025c07f86eb0dce10ea0cbccf3053906261c082de823f23b440640d78946058406b84a88143047c082897080b325bc10d8173090a0e0c4198197012e09cc02c80a10312072c09c84d4823f25c4219811f12f1067e15382dc823f017c2a8811e832f25bc10d80d106d1056e4b780d10ec20a141f583d6823f047c4b881fa823f017c08f8129083e25bc1cb80d102b625bc06884a300be047c0948397085225c432089070d9604a420f887510d21fac47984ed1106065c0f483370e661d3c0c586350d71056e4b9817304360e4c1b481d0825325c4320890710ea21a43f5867d11e6) (ReplayFast.packedGroup 6 0xd8417683ea8277121c4bc81d904b20f9c1ef4119844a0622081c97111e6351c6538641120e33744bb808f129a33bc6a98c930d261b7467982cf10fe00dc16585bf09c612dc45188bd10f6046460640a592de00cc0878971090e253409880cd00ba19044838a2d12f202844bb8383094602dc104894b128e18241748635019e09cc3458663040a21640a0813b0a12041c18c83df0c5e07cc054405d92de0e0c01980b7041225e4217822108ee029421c8047021205e445d805c819b032c4b88105129a33bc0f78487145a00cc4b78131014225dc4b881bf0206337446a8007162e01a43868bcd170e03b44748b990f3e0c841c180b7120e03fc5f0806f098a069431b824f017601ac1e982c90896237c6a382bf194e023c6a9813d006604bc4bc83e9145a25bc09880a112ee1fac4b886e5026a228445e80cd10ea095209ecc93099e23cc14584e30d2622f436e811919e63034167887b10fe228c22c8036826325c447980c9101904661cf859309b2046208ac3fb07f20e3a07dc11306de038a052c0a50065039e0b984f481cb05e444540d1870e13c43264093851a1792024c60902c208b401980c5041228b43a7866303d201dc2ae809309a212c44b7862500910336019896f094609f4483836b0eee08240628635145a033421d85090ada04c434540cd8dd21022059c28f051a198c2e9827300ee1e32054c25b0c7a0452021c04303b101a65e6877b017601a40358b9912e22e1c280879f0151028616a836709460314104848d0c02174c147828d02be05e43458203043e02844b84043851e057402140b1883a0f4c26e8bcd0175029e4bc825901ea0f9c0d5408d8d3e0504382808c812b16242234093843e1cec08b408f812625e41d4849f011e121c0be867e81272464421408f811e113c179845705e200cc48c863f041207e43a78842811f0b644bb8075006502363e288e50d3d01d606280e480df2e6404740658b061c7202cc96f0172070a003c971000e069c251843280a725bc3b6808d042e21b2027c6f301e500fe4798970806307bc0b786830a1212f4305400986d609f42ed4007800e02544b84007834e25e41cc8971086604fc4b88009009e1b041a188bd00b2001c01887eb068e200c24388c100a601bc432893d11e625e413181a706fe190406284cb0e0a065c0a0803f02ca131c0c681b9049a02c402282830c121a2a02cc56f00e9014e0d386530865013e4b88007034e25dc3298432806300240038971034e013c4bb80190fd624f42d386c1124a069c1bf813f0c821b9c375803102ae19cc4b78053082100c63208274801325e40038971034e25cc24288f30012013c4bb893d00621fac17580648063001c4bc8973034e013c00480590061019637a86bf0d2a13ca02cc977127a25c447987eb0ade21941a3816d09e6006417387810a5e0952027c0c30ed500264b98007034e030c3b58008806325cc131804f12dd00264b88977127a0192003c00712f20e640d3400792e210cc4b8803100b2069c003828d051e23cc36089070c82069c27184b7117a01bc34540078062069c062800912de0e0c2da8977127a1b043f58925129625e44b88105072e04fc32089070d9601643278343019a0d1c45e88d100de219404980fb0dfa14d40a685250412064c376824d107a05440688635032a001c1e2837104460842049c97710ca24f44b884f303160b9c27281ce801300c43608971027e1d040048977127a1fac492864f129625dc32085050bfe2254483873907ee20dc06682fb0a6a02ca004c13f0c8214143a085ff120e069c1b382d51122176c1d981430012212c396893711e2158a018c9710866069c4b980c3006101f608681b2806301644b9850f12e201644b9803112de25dc2a8403192f2121409f89070c82069c062836705aa08741ca837b12de0e04463813d04ca05a41cb8229040e1c44347862f1306039c1ce80a7036200c202cc97100b210ca037c73b0b2617b202cc979027e241c4b8864100b225cc36586c100de23cc4b981a70c1204fc483864100fa1b8c27188bd0126031420b864106ce16d4385819f02ea191c3a7896f0d421ea41d7409392ee060449e818310ca1fac1c180b10d7e097c19480930e9d01be4b9840d0826069c09f813512de0fdc463874103ba09940f882f702820c7a02cc8f312f2057c0b08907034e031437184e3117a01bc4bb81b71172016203ec6c100f906de17c897710ca08020c6c18d0ae102c64bb893d0d821bf435f814709f202c20c8c5090a0a19e44b7407d929a01f4162413586d609f40cf400992de14143a086c10dfa066c2a383ad026a213c1f88539001217a4199418390ca1e3a0c0c97710ca1fac49e896f0e8214140c0818511220c0c0c184270c9a0c3c358845104ee06bc0c8413d8c7a04f20bbc2870c7501be0378176833f128c30485da82af233445f88bd0c821d040c080750df613f433686a280f71b6413740758302141a01fc64112de0e244bc8019072e098c4b986c10d0e132c381819700ea05041f3816503b200fa025c07b10d2012a03cc079033d02ce06885208133127c41a80b30e9d023e4b88b87011d01964798157013225da024c505066900fe01f82c10092043c03284b50bf906ce4bc81b9072e170c48d83da8357197413b41a98282170a0b2c16512dd06364b884eb0d62))) (q (q (ReplayFast.packedGroup 6 0x2004389802d120e00cc04f864b0ba2020c08e885d12ee12f4442888f04b6036c05e407192f20e5c1fc831101020f7a02ac0b10c96241c0a0874309b2220c4008105000e00cc1c5809f041225e41cb88f3025e04e403889730006144c39d80a701da09dc0e284710ba219a42a781bc803f0e2c019896f0166083c01684d91106241c3718105013225e41cb801b003e04bc1f48115050a0f041e4886f049a11c402a4099813202e205ec0330e8e041c10f85090d460fb407f847a813325e4019810f02220bbc08681130b86026423a858481731ff41f689728167241c06486e2816300cc1c580090abe1364441409f8daa220a027c209009d01f6087807c8133008400e80f480b301640194015817a00542b0409585aa02fa021c2090085023600380e480f7000c2ec40798162046a024cb87009101963a786ec800f001c0194031811a0ce4018878112e10176320897080a7106c106403192f205f424f8031013e25da023c9730c4605c2018c08d02fa127c018896f0066117c18682f100ca0262018c08d00f5002600483b112e5002603b80311122002416a85b712ed00c6001896f01720e0c1108477008e0824251843902f205ec05985b512ee1fac22a803112de01dc2db80b908ee088413986f90a4e0c6c1fe40318bb6025411e80cb03b10026448815900ee082406284a30bc600c4004800d0ac21414309400980f201dc004828f0ba604b42db805c801300c425180c500f2082403b85b712ee0d9c041846d0b6a1a44183805306260022018c0770b6e00c204ac96f019a1e1203bc119012a25cc36680770aee25ba03bc09512e604640bf86ed00ee04640bf86ed12f204d408c817f0dda100c20b83970b22082408b8225042e0494425897111e60a8412683c706c2067a03bc3bb00021d3c03b862c824b02544b9808d023205fc3768133109e212c4b88125012a25cc046811902fe1bb40af81610412001c172860f077e1d8c0da412592ee173c2c5866f026a25ba04ac591024a163408c817f0412045c10f854512e2128c04a81330b161574094800103ae05ac0f8412592de160c2d94119823204944b9411980060462094c4a3041204a2092c5830aee059a091c971170e01242bb8b1682430e0c2da4119811a213c49088bf117a2322084c96f0a0a22443e187c103760492071c5e701c5040e4b780b7008d0176104897700620172080c0770c5903fe327897281eb23044bc81b9123903b60d681a308e205fc49240e182fa0382075c50112e103860bf81730076000c4b940d183c625da066c0dd02a902a6432885a8143000c05040a78d9a000c49240a584120cf2050c3bb12490256116863d03f1024e37989070201023e4b9862303aa1552046c39912f101ee3f5881e80db01c403681a280f3001c019405d8cc6183a029c6630ef2074a027c0b700f101260768b990a02048a021c0b70bb9000e4b88003086500e605d806b11d20fca018c977048606d2004c979072e032c07a8042800725e41cb803300720314251800312e2082424380310bc60024320897080130024143865303fe1c1400c870912ee050447a87eb0a82219402983030b0e1bcc12a805c801300cc1048039018a128c001848712f20e5c01885e30012000c4b88303009100260018891001225c44a58947112a06140f8850507ee1acc31286e9009e0fc445e807b11e212da02ec8e30a7a06643d387a080a725c407088bf01d6058c47f8a2d064a23cc0018891011e252c3f588651056169c2a38935029e12c2024c00312e228b43c58049117e0c92024c979006600e41cb84870772082406284a3000600c42f1800912e221bc1ab80f68073000c0d0897080630564116840d120e1d043fa81410e0a19841ea4009800625c40d0803312e2000c51680a112ee15042b785871105000e4bc896f0262000c1cb89788007000c019820f0261000e08c8487145a25344bc803312de04c40508cdd12ee02dc2518383000e2f345c3824f01762c5c076806b07a625c41048cef019a01745cc8069037e241c28086410f3e0b2407f832117c201bc004842d084a0fe4205840d08961fac31a86b90006041446f8d47006225bc1c180b703da17dc029850904ca1bfa018c4cf0062010401c84a3006625e421487fd0d1500e61c688650c6e034415f84c5020500c6019897112de04c42438a2d12f202844bb81050c82252c4a381d903720a1405382a9049a1abc35988f3086a1e840908935091100264b88487129a04c4066805d0c82241c0df8979006625bc05b8383011a25bc243894d0262033402e8971070600cc05b890701fe1904516810f014a002424380310d5a12d4284839a801325c40198131094625bc052800911e619044838a2d12f202844bb80390fd621941cf84e3096e244445e84c70296051c1268093009100e64b880330262128c4b7894d014a0024479810f090e033402e8383016e241c07f8641145a25e405089770412252c4a38635019e02544b78383094600cc05b897907ca0f8c05481410cd600e410280b3102d02a61f183e5094625bc1c180b708761424084821707d6205c0f9828d01521a2a04ac3dd07be050412f81530d4e10ec34586b30a0606444558435092212f448b8911105614a404a408d827607b43b685f7043e085c28486b9073610ec04681dd0d6a05043ea838f0886) (ReplayFast.packedGroup 6 0x24d449784ed089a03541184023801600cc38e85a30abe009c3978971004e25cc00180cd11e602141dd4005804600140198161003e02dc11084a9082a00cc0b0804d01be02d2002c0230016007c00280e901ae00a2002c00b000a128c01440058066008c177802b000a0434087800b005a00c4019800b00460bbc086802d0056043c4328971006a1924126877512f20b6c1424031806200cc00f8161041202dc0fc817f12e618d4432803712e6000c3e88039004e25cc00180470f5a02a201cc1dd028a050420585c2806f25c4324824d0eea25e42008284806b009c3d7888c806300cc011816101be02d2016c0330056007c0b080b7041225cc31a802d10ca0444087810d02260a3c03b80b512e2094c01880350f5e16da01ac8f30f3500c643288a512f223cc1cb8799120e093421d828502821adc12c8666805700cc0b0856d01d2007c01980b7041200b4254811709260fd420f824700b5008e011800b005325c40f0871d0afa220a011c971001625cc0068011002e009c0018023127202ca011c0330052008c4bc8161019e00ac1b5803100860762015c033005201344b984a3016e058410486350a12002c483843b0282003400880170006011c47988d702c2033c126876f005607b41d3402b92f206e408a8284805300cc2518161016e08244b98635006615b40058383051e21940b080b504a623cc3cc8775001a25cc00183770ede09340678011002e241c014867112f20e9c0f680db07f20a12014c033016e25cc25e8107021615342a38505044218ac02f4021851e23cc07c87d30c3500766a38431006d005e019817f0d9a0192005c033041225dc00580610946001c4378027002e214c00e817f0042183c2d28422804323cc4b8401d8b4600ca00bc027001625cc00180610162128c40e400b806601844bb80b7003e002c16b804f02fe25cc104848d0e9e18d42548017013a008400e82ef10de0154013800308aa25c401a80330452027404180b7004e08244b98003005600a407284a5020e03ec25e8319063625e426683eb0cb900d602081d903da01fc276808f11e61122005c033016e25dc246801700423444030801f181a01546498007179a1cdc5cc800b056a21bc04d8cdf004e25cc00180530a16329c267827f0b2e00e445b838d06ea214c20280910ff20b4401a803b00e2048c076405390de009c072805312ee0a644bc4053806625dc05b848d002e0084030801f003a21bc3a787cd008207644bc840510bd00d6019801f016e08240bf841703f10086019806112ee174c0904017806601844bb801f002e05e4027401d806601844bb801f181a0cc4246809b000a008400e80551926001c0418cdf004e2f341048be1006a031c4b840359a8e11b4046822901a20c24124877d10e20dbc68882d7013a1d3c016827f080a01e405d870119de0ad402980330e9e00b405b802712e6000c1108737014a01343c2845501ba0fd401a83c680a701f403188b7012212743fc88df097225e41cb805303b6019c0a48431006d018e0038bcd0176324c5cc807d116e2e1c031406780662f840038bcd12e22e1c12785950c4e211c64980ab04c221ec329813680c7001c5e680eb049e0fcc00f8c0d00c6049c169405b804e25cc00180e108aa0f1a02ac6bb0065004e0198013002e05e4032402d806602dc24c82250951009e0038bcd0986007c6068027116e016c035402792e202643f589770fee019c048801f181a001c5e6800b04ce026c66f8cef004e1fac01640279926127446f80c7006601cc3f58977000e34443fc82d10fee1ffc02a88010c56020c0308cdf003e30345e6820900e205240138801015e220a013c02703c202b40698b170092098204cc80112de15bc44140719a8e10c401b40678fd600b403987eb19be324c0318055000e007c6068bcd17c2016c31380a3026d016e02a8b9901d60fcc5c3824e80ab0184065886f12e20154039896f0882162c02d4055806601543ee80730fd601844bb846d0e7a05643ff801f12e6000c052818f00fe0764038889108821b6c2e285c70c4a026202ac03300e61f743f5897708da1cf402a81d9033a01c202dc8011105015601980070fd625dc104860f02fe1f741b9808308da068c0468973000607b4348805500ce11ac02d8871049a090c39380c10cc60c3c0f0812b004e18843dd40738fd61f744248971006606d41b9807281db09840a440c79166047a056c0c7015a02bc27e833512e103960ba838310b5036e4b9800303da06a40a2401f8b06007a069c08d02b501c603880328063008400e824701a5007e018801e814f00c405340a180620282066c0310fc900ee018803a806f00c401b40878062021a03dc03100f50326018856a817f00c43b140bd8062169a05cc0310dc102ce0188924816300c4490409f8062249204cc17f02e61332040c19b06990126024897080fb2f844b98b9903920d5434483f2807b0dac01e80e280e325bc110810280c325c41c5405580c2068a016c7dd06e600ca00fc97111e6136448384e30f1600b405980b9003e0e2c019896f0166083c01684d91106200404f897908e21194492800312e602e4231807c803f020400f8055071600cc4b780b3020a25e41cb88f3021e0444086811305de06e4184825910ca01c4142834b049a13b43cc408192de02cc26c80b11106)) (q (ReplayFast.packedGroup 5 0x16cc4b7800312ee05cc10486410032231c03a8891101a06bc08b80e7117e087c049400584aa1e02001c0010066000c00f80610b6625bc40087ff045625c40568882800701840008033003e16cc4b7800310de1292001c0010066031416a80c3094601dc37b817510de2172000c001000a25bc013886f09490006030803312e600144b7800119de154c03b80f2800300cc0018007000a25bc4b98741003e01dc004801312e209cc38b80f3033612f400a81d3000218ac483800512de141444883b2800700cc062800300ee05644b8817706d600144b789730e82194c4bb88f3045a141436b80808007007c01984a3050e00144b780c512e60034005837f000e009c00180130d1609cc0e883a306b608e420c8881049a0edc4b880b111e60a841c782550282061a006c03312e605fc36686ec801710b44bc4007800e002c01980c5008a25cc0068011002e0584002896f09461d04432800f00660314147837f02c2175402887f104a625c40108978801f25e4216897103fe23cc01389730006036c05c89070d0220aa005c973001a004400b8033000a25bc4b98741000601dc0048505120e011c08440078066002c4b9800d0022005c007800512de031410484a30e822f8458a877b00f2009c0038bcd000625dc66f808306ce025404d8ca7003e01dc4488009181a01a4037804904ce112c27d823701fa141430882510c6e00f40718c9304c20094267805719e60cac168887b0b3216fc16580870039002e002896f12e61d0407780f101ed00160198005004e001c10489730006002c4bb8061010625e42368089011601b40708455022a1a12005c9730016009c00280bf12f2006c0118471009602f2011c54f11820e5c02e832e803725e400d88c1072e00fc1d0401b803611c40058973004e012c05e401b8066002c00288650e3a25cc05f897910421a3412685a30f31002e4b88033000a25cc01380c9025e0a2c21988c1117a25e41f4800b0dca11c403b84d90141002e4bc828b117a23042198973004e0324002800300161a14238809f01420784014400b8066002c1c8843311e625cc0df801f0c82241c002801b03de02dc104875b07f21bb431a886502fe036c1ec400b800a009c4b980c9025e002c03d80a712f2230423883e90caa0f2447a843d0d2d002e2f5843312e10016002843312e10016002800b12e2082c1454005870600cc00f8013000a008c13e836b094602dc139835a805300cc4b986cd002600a403b800109b20eea014c0330cc604040e940238066008c4b88973005205fc36786d1020201dc00b800103ae1362014c023001625c4019807710ca25cc0018027013e) (ReplayFast.packedGroup 2 0x38001000625dc3f5881d0f0225c2000c033000200140ba801f018a05cc1048979001207f41a98891111225bc242802f012e016409c80d880130004002821b12de2242002c009000e15f42c0800512e1002600189770fd621a442e400792e223cc0198001003e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40808400800a400000080002000000000000020008000000820100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40808400800a400000080002000000000000020008000000820100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40808400800a400000080002000000000000020008000000820100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 59, 87, 101, 157, 175, 202, 205, 207, 219, 230, 235, 243, 250] 0x40808400800a400000080002000000000000020008000000820100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j11.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j8.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x6604c)) (.fork (leaf 0x1722c454889) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x13c848))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xc157b2f4)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x202384688a1)) (.fork (leaf 0x1021f43a83d) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c4768e9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xdd5b3364)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d439855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x17627c4e89b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x105163) (leaf 0x122894)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1f63cc758e3)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x1298a2)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 4 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 2 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x1021c434851) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12222408809)) (.fork (leaf 0x1d62ec558a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xc8589310)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1922a444809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1da394568a5)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3945a875)) (.fork (leaf 0x1822844e899) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe2dbe37a)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xee19c2b847)) (.fork (leaf 0x1822c456891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23bc758cf)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x124898)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ce38c63867)) (.fork (leaf 0x19e27c4780f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb8569236)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x2023fc70881)) (.fork (leaf 0x16e2bc53827) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xf05d9256)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 6 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1de1bc3382f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2402803004003004)) (.fork (leaf 0x1762b45588b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239c54869)) (.fork (leaf 0x16a2744a815) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xc4d82302)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d6394718a3)) (.fork (leaf 0x14624c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1ba3544e895)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844f899) (leaf 0x145e84506))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe05b924c)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21dc39857) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622bc54831) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1422744a81d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x123896)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19e2444788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xb4561234)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xecdd2254)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 5 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ee35c63897)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x420740c815)) (.fork (leaf 0x15e29c4782f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1722644a889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x121812)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2744688b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1de39c678c7)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe65c5250)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x20238440861)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2fc5089f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xdb5af24a)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16228448889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xbd5732e4)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7)) (.fork (leaf 0x1161a7) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xf45e1258)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 8 0 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 12 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 19 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1aa3144a855)) (.fork (leaf 0xde1ac2782f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x73066)) (.fork (leaf 0x1762bc568ab) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a2744c895) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc357f23c)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ce394718c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722dc53837) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227c4e891) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xdf5b724c)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b859)) (.fork (leaf 0x1ea1d432855) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1762744d81b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xd1d9c336)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1d239c718c7)) (.fork (leaf 0x10f18d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb255d2b8)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10f1a5) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xeadce252)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 5 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 9 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ae34c63857)) (.fork (leaf 0xee1cc31833) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1422644b889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd619431823) (leaf 0xca58d240)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1d2394718a5)) (.fork (leaf 0x13a2444688b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1ba354668c5)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227448821) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xe45c124e)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021e43a869) (leaf 0x133836))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e22c456831) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1be2844f89b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd95ab248)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a224447889) (leaf 0x125643274))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xba56d236)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c470881)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xf25dd256)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 7 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235c63897)) (.fork (leaf 0x10a16f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11620c05803)) (.fork (leaf 0x1d62bc558a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ae27c4c897) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xc6d8623e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d639c718c3)) (.fork (leaf 0x15224444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1ee35c5b897)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c22844f891) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12781e)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b23544c859)) (.fork (leaf 0xee1cc33857) (leaf 0x10960b264))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xda19426845)) (.fork (leaf 0x1e22c457831) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xd5da4246)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x15e27c4788b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xb6565234)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023f47d8dd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xee5d53a8)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 6 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xce595242)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da39452865)) (.fork (leaf 0x19a2b44888d) (leaf 0x13783e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1de3ac678cb)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xe75c738c)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1f61ec3985b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x109151) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de39c5786f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xdc5b1360)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a625c49883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xbf57723a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x5702e)) (.fork (leaf 0x1d22a453889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12d82a)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 8 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 15 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 4 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ea3746a855)) (.fork (leaf 0x1de1bc35867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x6d05a)) (.fork (leaf 0x1d22e454889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11e88c)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021fc3785f) (leaf 0x110619268))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2e45b837) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3d479873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12689c)) (leaf 0x1da374688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23646b859)) (.fork (leaf 0x1ea1d439865) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xde19c17827)) (.fork (leaf 0x1822c4578ad) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1762744d893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd219431825) (leaf 0xd159b244)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb155b2b4)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023e4748b9)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xe9dcc252)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 3 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee35c698c7)) (.fork (leaf 0xea1cc31833) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x15222414809)) (.fork (leaf 0x1d62ec5582b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1101e9)) (.fork (leaf 0x16e27c4b817) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x120890)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x13623445883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ee39c5b8a7)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1422744c821) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xe3dc024e)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba3546685d)) (.fork (leaf 0x106a0b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xba16c2684b)) (.fork (leaf 0x1e22c456891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4d897) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xd85a9248)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de39c53867)) (.fork (leaf 0x14224447889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb956b236)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023e470881)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xf15db256)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62b45588b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13e2644b893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x11f88e)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e6394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x13583a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x17e2dc4f897)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14227c4c821) (leaf 0x146685508))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe0dba24c)) (leaf 0x1ba3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc39867) (leaf 0x1328b4))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x20230440841)) (.fork (leaf 0x1e22c457891) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xd4da2246)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d239c63867)) (.fork (leaf 0x19e27c4888f) (leaf 0x139842))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xb5563234)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x110a1f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xeddd4254)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1722844c889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xcd593242)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1da3a472865)) (.fork (leaf 0x15a2744888d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1a233c668cb)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xe6dc6250)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1be35c6789f)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xea1cc32863)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de39c678af)) (.fork (leaf 0x1be27c4d897) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xdbdb035e)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a22c448889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11d80a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x4e01c)) (.fork (leaf 0x1622a453889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x10616d) (leaf 0xf55e3258)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 15 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 19 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1bc3382f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2102202402803004)) (.fork (leaf 0x1762b4558a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xc3d802fe)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14622c41803) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1c22844f89d) (leaf 0x145683504))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xdfdb824c)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c23646a899)) (.fork (leaf 0x102175) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4578a9) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xd2d9e33a)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3a473867)) (.fork (leaf 0x11718d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xb355f2bc)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x12a824)) (leaf 0x1e2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 5 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 9 7 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1e61cc31833) (leaf 0x130830))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xda1341680d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63b47586b)) (.fork (leaf 0x1b22644b889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe619431823) (leaf 0xcb58f240)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea394718c5)) (.fork (leaf 0x19a2444688b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c629451883) (leaf 0x14585a))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1288a0)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021e43a839) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1b23542c855)) (.fork (leaf 0x17a2e45a895) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3ac738af)) (.fork (leaf 0x17e2844f897) (leaf 0x142854))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12581a)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xbc5712e0)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x5)) (.fork (leaf 0x10d1a7) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x12c8a8)) (leaf 0x3a43c86d0d61a630849052))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235c4b857)) (.fork (leaf 0x1021c43786d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x14620c11803)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23a472869)) (.fork (leaf 0x16e27c4b893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc758730c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d639c71863)) (.fork (leaf 0x15226444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x17e2ec4f89b)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x148689288))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe25bd24e)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23746a89d)) (.fork (leaf 0xee1cc2b837) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xbe15c27847)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1121ed)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x141852))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xd65a5348)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee39c71867)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11b806)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12b826)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21d439855) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13e2744d893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xcf597242)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2744680d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1d239c728e3)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1101f7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xe7dc838e)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023846f8a1)) (.fork (leaf 0x102a03) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de33c5786f)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xdcdb2362)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xc05792f0)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x5b036)) (.fork (leaf 0x1722a452889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0xf75e725a)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 8 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 15 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 4 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 20 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba35462855)) (.fork (leaf 0xde1ac3382f) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x6a054)) (.fork (leaf 0x1d22c454889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x11e80c)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x12681c)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c23646b8c9)) (.fork (leaf 0xea1cc32855) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc568a9) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd219431845) (leaf 0xd0d9a244)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1ca2d452825) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xe95cb252)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be35c69897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce19431823) (leaf 0x120810)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1e63ac71863)) (.fork (leaf 0x11e23445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1ea3945a8a5)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c22844e899) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe35bf24e)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xa213c2684b)) (.fork (leaf 0x1822c456831) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xd7da8248)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ce38c53867)) (.fork (leaf 0x12223c46889) (leaf 0x13a844))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb8d6a236)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x18a15422843) (leaf 0x2023f460881)) (.fork (leaf 0x1ce2bc53827) (leaf 0x149862))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xf0dda256)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x10aa13) (leaf 0x11f80e)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e6394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1ea3545a895)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844f899) (leaf 0x146685286))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe05b9370)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b235464859)) (.fork (leaf 0xf21dc33857) (leaf 0x132834))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c457891) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422744681d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xd45a1246)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c638a7)) (.fork (leaf 0x15e27c4888f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xb4d62234)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xed5d3254)) (leaf 0x1c234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 10 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee35c63857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xba1540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b22644a889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x121892)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19a2b44688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ee39c6b8c7)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe65c5388)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c237c6789f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd219c32863)) (.fork (leaf 0x17a2d452895) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3ac678af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xdbdb024a)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1a228448889) (leaf 0x13b846))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xbdd742e6)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x87)) (.fork (leaf 0x15229c52889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xf4de2258)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 15 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 19 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x79072)) (.fork (leaf 0x1d62bc568ab) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x12d653278))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xc357f2fc)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ce394718a3)) (.fork (leaf 0x12622c41803) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ee2e45b897) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1f63cc69873)) (.fork (leaf 0x1822844f89d) (leaf 0x145683286))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdf5b736c)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c4c859)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x106605262))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc56831) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17627c4d893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xd259d338)) (leaf 0x1111c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239c718a7)) (.fork (leaf 0x11218d) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xb2d5e2ba)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1111a5) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xeb5cf252)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 5 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ee35c69857)) (.fork (leaf 0xf61cc31833) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2944682d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x1722644b889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xcad8e240)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1d239471865)) (.fork (leaf 0x15a2444688b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1da394668c5)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14e29451883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x128820)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021e43a859) (leaf 0x1338b6))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de3ac738cf)) (.fork (leaf 0x14227c4b88f) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd9dac248)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ce31c53867)) (.fork (leaf 0x14224446889) (leaf 0x125643484))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xbbd702de)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x20238460881)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12c828)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3646b857)) (.fork (leaf 0x10c16f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12620c09803)) (.fork (leaf 0x1762bc5588b) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x10218428821) (leaf 0xc758723e)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d639c718a3)) (.fork (leaf 0x19224444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x14227c4e89b)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x147e88288))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12789e)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23746a8cd)) (.fork (leaf 0xee1cc33837) (leaf 0x10960b414))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xea1942a845)) (.fork (leaf 0x1822c4568a9) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x10f1ed)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd219422825) (leaf 0xd5da4346)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee39c718c7)) (.fork (leaf 0x19e27c4788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb6d66234)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xeedd63aa)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 6 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21d439865) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xced96242)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1378be))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xe7dc8250)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x116a2b)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14267d284))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xdcdb224a)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1a626c49883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xbfd782ee)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x5a034)) (.fork (leaf 0x1622a452889) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x12d8aa)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 15 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 12 6 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 4 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xb212423809) (leaf 0x72064)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xc2d7e23c)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1da3345688d)) (.fork (leaf 0x1722dc53897) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f63d479873)) (.fork (leaf 0x14227c4e899) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xdedb624c)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d432855) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc56891) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1762744d88b) (leaf 0x140850))) (.fork (.fork (leaf 0xda19431845) (leaf 0xd1d9c244)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x10e18d) (leaf 0x138840))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb1d5c2b6)) (leaf 0x1101b9))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0x2023e46c8b9)) (.fork (leaf 0x10e1a5) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xea5cd252)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 5 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 4 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61d439833) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x19222424809)) (.fork (leaf 0x17a2b45288d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1de3b47586b)) (.fork (leaf 0x13225c4a889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc9d8c240)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x10f1e3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x115623444))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1f63ac5d8ab)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c22844e891) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xe3dc037e)) (leaf 0x1de3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021e43b869) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622b448831) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c4d88f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd8daa248)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee39c63867)) (.fork (leaf 0x16224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb9d6c236)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e460881)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xf1ddc256)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 7 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x10616f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762bc558a3) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e23a472869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xc658523e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13224444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1be35c4f897)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844f891) (leaf 0x144858))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe0dba372)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1dc39857) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xba15426845)) (.fork (leaf 0x1622bc48831) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da3946686d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xd55a3246)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d239c53867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xb5d64234)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148860))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xee5d5254)) (leaf 0x1e234467851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 6 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 13 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa213425845) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1b22844c889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xcdd94242)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1da394628a5)) (.fork (leaf 0x19a2744888d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1da3ac668cb)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xe6dc638a)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe37c6789f)) (.fork (leaf 0xf61cc3585b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xde1ac33863)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1de39c6786f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0xdc5b124a)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a625449883) (leaf 0x128649276))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11d88a)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x4f01e)) (.fork (leaf 0x1722a453889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xf5de4258)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 8 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 15 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 19 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xde19c2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xc4581300)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d6394718c3)) (.fork (leaf 0x18622c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2d44e895)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4e821) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xdfdb836e)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c23646a859)) (.fork (leaf 0xf21dc39867) (leaf 0x107607262))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1422744d895) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x123816)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x13e2444788b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11a804)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16e2a4538a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x12a8a4)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 5 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde13c1780f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1422644a889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xcbd9031e)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ca38c628a5)) (.fork (leaf 0x15a2744688b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1be35c678c7)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1c629c51883) (leaf 0x1458da))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xe5dc4250)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021e434859) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1b235c2c857)) (.fork (leaf 0x1722d452895) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac7386f)) (.fork (leaf 0x17e2844f88f) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12589a)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a224446889) (leaf 0x126645274))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xbcd722e2)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x85)) (.fork (leaf 0x1101a7) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xf3de0258)) (leaf 0x10d1d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 7 7 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 19 3 (by decide))⟩,(bitC h 40 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1021c437851) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x18620c21803)) (.fork (leaf 0x1d62bc5588b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d239464869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xc7d8830e)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19226444809) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x17a2d4568a5)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1c22844f821) (leaf 0x148689510))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe2dbe24e)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c23746689d)) (.fork (leaf 0xee19c2b837) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xde19c27847)) (.fork (leaf 0x1622b454831) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13d673282))) (.fork (.fork (leaf 0xea19422825) (leaf 0x124818)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb7d68236)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12b8a6)) (leaf 0x1c234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 6 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1d439865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xda19416825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e2744d88b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x122814)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x1da3ac728e3)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0x112a23)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x129822)) (leaf 0x3b86f0d019e3286308e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2023846c8a1)) (.fork (leaf 0x1021f43a86d) (leaf 0x134838))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x2023f44087d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023c4778e9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xdd5b324a)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2644a893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xc0d7a2f2)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x5d03a)) (.fork (leaf 0x1d22a452889) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xf7de825a)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(conC h 8 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a6c2be43198fd207420b5c16b13f10c5e084813103ad0c563e187c5142d0c4e3a38a0885bf0b7c50243118f6a2ad43d942bd857a280a181c39114c20e4a180c1d705b21ce43dd407380e6144c50142f993f2042c201816085ef26b434b42f582160e2a178c9f90bb618da177c1e50b6e183c2d842eb856e0acc0e9416582ca27e2174c6b505b10b9e3db8ab10f750b663e387c103ad0b5650084b90f8e1e7a166c55d13e90b1e19782c588b610ba15ac83b05690af60cf8811056b20fc0eb42b18ac227d214ec45d085d0a6e3f187e703a1067e501880d033e204214cce7d1d1908ee11d8ce0852f08ec66f42818476337213fc23b19b509e611d8cd88417082c5fb427784162fd213ac20b17e509ce1058bf084e3082c5f7421184222fa2137c21117cd09b61088be484d708445f1426984222f8210ac2151795099e10a8bc884cb08545e34261842a2f1212ec2151785096e0058bba84b3088c5b4425584462d9a129c22316c909461118b62849f084c5a3421b84362cda126c21b1669087610e8b28844f0874593420f9632089c1078b0a8497089c583424993e617a2123c9ef098909163a288ec848727e431f8a8d0c7909062cb8599142d08fe503872311fe2302027c04f039d08f6679874719e908ee66a800119ad08e635186a50d4e1aa40eb87df0fc2285a11bc2fd05c105860b089f8845701b40344225913e22840e8421f967e2d0410cc51113f508565df81e5178108465ee8bdf021f17844fc810f0bca2822106cbcd14822f3a105cbeb03d62fb2104c54913fd081e5d68bab170628f45c2400b80162e645d4400b8456082c1118b6b04422d7410f8b4d04362cf410c8209041a084410a820700163a2c7448acc8017002c56d4207840e2ba210ac21515e508461088b00841b0834588420984122c8210cc219165d082e11182210426086c10e8b7f17022dbc5b48b5916b62d445a48b3716520894107820b16122c2c5828af901522bda112cb19044a2c52115c2230442084c5ca8b9717062e141148b7b16d22d6c5a38b3f146a2d02114cb8517062db451d8b6e844f089c57a81dd15ed089e1058af8844b15cc4fb422396be079c5b042218426087c5a542138442088c109820f04162c6c58e8b1516122c2c5828af901462bda111c21d1655088610d8b38843f087c10e82191659087e10d8b3a843b2c8c0018b2484372cc40ef8b32843308241098b1e841308341048b0e841b08441068afe842308541088af0842b085410c8e891d0e2b2a10cc00b15b108561038ae6842708241078b0c841308341048afc841b08441068aee842308441098e871d0a2b22109c00b15ad08461038ae4841f08241058afa841308341048aec841b08341078e851d062b1a107c00b15a908361038ae284170824575820b041a3a0473f8ac2841b002c568420b840e2b7a104c20904163a0c7408ac48417002c569420995c2081e4f88adc801727b4567400980122a040054205801229fc00541f7801229f400541ef801229ec00541ed801229c40054007801229540054005800a289c00341eb800a289400341e7800a288c0034003800a288400340018002287c00141e58002287400141df8002286c00141dd8002286400141d793e627bc50941d393e227b450841d193de27cc50741cf93da27c450641cd801627ac00441cb801627a400441c78016279400441c58016278c00441c38016278400441c193ba002a0dfc9db001506f64eb800a8363271c00541af938a002a0d6c9c1001506ae4c0800a835325fc00541a790fe002a0d2c75f000d068e3ae800683431d6c003419f8eb2001a0c6c757000d06063aa800682fb1d4c00341798ea2001a0b6c7150005057e389800282b71c4400141598e1e000a0aac605000d053e30180068277180400341338bfe001a098c5fd000d049e2fd8006823b17e4003411b8bee001a08cc5f5000d045e2f98006822b16bc00141138b56000a088c539000d043629b8006821314d400340fb8a66001a07bc531000d03ce297800681e314b400340ef8a56001a076c529000d03ae293800681d313ec00140e789f2000a064c4f70005031e27a8006818b13cc00340bf89e2001a05cc4ef000d02de2768006816b13ac00340b389d2001a058c4e7000d02be27280068157138c00340a9894a000a051c4a30005028600384a10009027e003849f0009025e003849d00090256003849b0009024e00384990009024600384970009023e00184950001023600184930001022e001849100010226001848f0001021e001848d00010216001848b0001020e2428008810311fc004407f88d2002203ec467001101de20e800880df0c640044067842a0012032c20f0009018e104800480c3081c002405f840a001202ec1d3000101660e7800080af070c0044055823a0012029c113000901460798000809f03c4000404d81d60002025c0e90001010e0738000807f024c002403d8116001201cc089000900d604280048063019c000402f80ca0002016c061000100ae0288004805300c4000402780560002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x22fc503457d91ee28220fbc1f7139115ee00287608af323b4504448391ea2822102c2050905034606889f485cb0b9450242e385c628122bbc2e1140915662ac89f48aaf155c4fa453b83ce14ea2b8c813140515be4078a028493043c12441d5800207522b6c811140507b60f688828ac31e8c500455f8f4228021b4c369140d03d60f280f485130a24501428b8516280a147c28f14050a361468a028abb07ac303455b83be01a2065c0cb13e9035606a89f4819b03344fa40cf819e27d2069c0d313e900ce0ee803282cf059c4fc4217800a085a1b7c36f140d0db61b68a0686d70dac503438d871a28221cac39514110e4e1c98a0887230e44504416382c627e202dc00300b5153e0f285b08393001c0e445499182281a29fc8c3140d14f64628a068a731e6c50045378f3e280229ac98d141514ce33b89fa8a6322ec50344318862282a297c58113ed14b60ef84fc8a5716144fb45298af627da293c58313ed12262be89f687531b5c4ff43a38afe27da004c009091109961d183a91429094e503895508ce109210ec26504a62ed45db82070a4e094c5da820717562eb45db858f17362e7c5c4821d16da08245b7452793ea2e645cf8b89043a14965b68b6f013b027450242539732094a1f8cd9707e23662290ca0908be282408582148a2727d436f850f059904064fc810102de05aa288cc2d0c9630ba194c329039d140e4268855142d132e2658b1684a7094c5d143238646395227dc3231ca5087e10f8b42895312a45a944f994061c9c432880c89ef27ec286840a89eb18e44fc44f38f3a2802205c9fb0d4e19ea1fdc40b07f62852278ce3512de38da277c1e70a1a216429d44ed98fe1aac64044eb9b2e21046cc44e98cae060c0eb800503a5096e65d825b1971139e6468c7f1902294a272cd470f923522271c84f142d0b6e50282db14720b92202c977080a2822270c201072913460858392899b13844fb44a785b2128c0eb416982d227e21c7c7e5058b0b1450542f78a460bda187c409024a0f5212dc9ff0dfa27da12ac30f13ee093e291857a845327e42ef841c8447188431181d084430e3c5044215881e11b2109c1dd094d084630f861903a108365008765128e1e8a105c9fb0cfe2a8c33d40a580a201740e7400b841a1334105821104362f6c10a8255049e002c109822104462eec5de822904b62dbc5b68bad17562cfc5a080a50a9e27d212dcb4716b6096c5b78bad16a215944fb425b96d22d5c5b38b7d17222e645d2424f849e2ddc12d82071719095612d820704aa2e445d3800b1779133625a8c04841b305c60a84cd041a301a266c21b17ae09bc13b8267896a300a10dc267099a094c5d3821b04aa2e4a266cbb904a62e645d1425384362e3c5c68229043b083c5b9421b841e093c5bc420f84a61334268821b043a132c10744d1843e2d12266c4a916a9132e4fb8b1309c22c52263ccc7000e3322262cd01000a340a261cd0f14021da468844c193ee372c43c8dcc888b38b420f8e2e86470c8c72884671c9d0c8e50383231ca2111472743238646282a25fce6d040a39ba12cce75001239da12ac24f16fa0964254822116b1093e12a84bf043e093a25fc4a916ad087e59f89fb1682087c03989f4896b2fe44ff862517f508f667a823d1412080c67944af8b8219da255c5df0de61a72254cb4f06fe2d42252cd411aaa355c6a38d491a7629ac69944a38e421e8a250c86110b6285a24fc445130a10da24ec6a70d4a0b6224dc7bd0f6e060424cc4d503ad124e3e58492892f25844a1893c892b19f44fd43b19c260ec470a44938fa2075a248c9491279123e5038725118a06040d287b4891b1d94245c9471279121e4fc897305e2121c3a083a6890f112c3d943a785e20742086ce13074e3852063c9f90c76046406381d681e327dc078810d0af9121623e86b7062912064058a0288ff19d44fd411993f2107408c863a88fb1aec35f82d888eb27e437f85d9083911be6cb8d990572215c5014445888a119c5034435886a282a030c2a500c20aa2236c201071511ae447889103a111a63b28a00822f27e408b81270c71119e4d089fa88c716240eb444d8abe27d2225c76f0ee207421cec39d073e074a219c33d0676073a216c87913ed03b64fb857f01da15ea214c80d1405109645e8a068847384c4818e148843214c42c81d6883f253c500441d8c6e27e220dca0903f20e7420cc395148a0e3a20bc6650cc2285a20ac47914090c8e7278e510646265450144138bbe28221f8c84b108e075a1f7ca4302cd0fb644d889903a10fae6198c4687cf145c34d43e5951616121f1c9ff0c121b5a1f0c81514050f6e3a2897506210f2618f834e876b0ed450a43bb93f205ac5228164876723c455888f4874b38f40f78e3e868b075c39d834506210e2619284368573365c15c8d98870b384c70a890f1222075a1c1c1d70e4220521c0c60b12790dfe29289f686ef35a46bf43759bae07b46ec43659cb60d921b9c2db14090dc6197842e86cf0c942184321864239921b2c3211cc50d061a08a0286bf23f447d8a16869f110c21b434b91e628221a4c5811512160a1a2c30b140907c60f88344868f1a9434f43458e56281a1a1c2dd14090d061458a5b05190cfe70983a11c290c8e72784491ca10c8672f81f71cc10c6e18d89f686331fac18c431b8af6) (ReplayFast.packedGroup 6 0x14ba375c3dd061d1ba65018727133e10a2373ca010976255429c46e593ea218c25d89f50a1e1bac2ac43d784a60f5c21d8a1484a7281c39385c104a51b6e2ef8523136a1a5a224c9a30892280a07bc53301ee125236bca0707de1a0a27cca03133e13e21f1c6dd07c50d8604c809b039d0d361a68361086d1b4e04c809b0ccd1b460c381850cbd05a60dc81688d9b16fc49085308d97175c34e41ad835a285a363c143147e0522362ca0303d20acc14746af86fe14a232ec2d90d5e1972361c0e501c6285235dc61b0c2e074235cc129039d1ad61bf85288d5b27e44b386490b511a6637886fb06bd1a4e07683a3018a0fba1d9c3b3141105e63d987b702f2031a259c4b304250ce64518a0b06722274504469188b22822345c1eb05d51a2607781090a5d142e4fa850b0b0e0b32343c40508121a121a3c5d7068d1a160eb82d90e761ef2341ca070a7a14fc39185bf03ad068629f81a1084919fe2df85a08cfb222444581d08cf71c742c144a7894e280233cca030a1a168c088856c8cef145c35384fd8d3e2a9434d43ef91fe24040eb43298a2a13f217cc9f903720be210cc21913e905964fc83ef02c90c9e1938328837306e40dd8a14806700dc04d8123006519d60ff81d487930f24505404b8096010c2d2466b941611742d28669830e06140e74105820a03d2333c337066a073a09fc13f14920502332c16f02e6074a20cc419141111262338449140d198e2a5852c860f0c1c4328a028cbf08cc11a81ce8cbb0c5435682d88cb71cfc2c1464b8e52280231fcda51b4e0ae46c58d6d1aed114e504839b08a60e5206ac9f501aa28cc067463d9be638222f7cdf31c0909fe6f38dc304fd17966ce8db08bc735cc6c645e19ae6361a2edcd4d1ac117366918d368987348c69e427984f2130a2e5cc85193117266428c9e8b8f12fc63745c598b231ba2e1cc5918e911962328c468b63302c612425d84ba307a263cc0b183d131613585e51b3d09ae12d85e31b11096e12d85e11ae9096e12685cd1ac5093611e84c71a9d08f611e84c51a7108f611e824d04d6096c675423d847a3492126c4e9049a172c65844e989d2172464d44e98996171c64344cb897e171463844bf897e170c62d44bf88ca132c62444b580021d043de877f0e2d119613884b5186909c612e8271184108ae0ef822a84bb09a412e8c0c888b19440bd84e8874b185c44581e50bb616e42d8426f93aa17ba0c5c4650315083e107826e844f083c5cf8227097e2eca134c20f04d211145d04323874a0c8a2f3c5e7064518ee7088e208c73383c71046379c22387a319ce0f1c3d18be6f68dfe8c5337b46fe46259b760a5a30fcd951b5518566c98daa8c1f36546d446079b2636a2302cd691b01180e6b58d7e8c03350c6ac45ff9a8a35622fecd431ab517ee6a28d5a8bf309d4697423b994a08ea2fbcca7047517d663e8c908be731ec64845f198fa324a2f6cc4f18c917ae6288c668017002c6204277801630fa137cb9f04d1083e137820f16e909be5b88b8a84b3399c12c42679cce39aa10dc21b1851092e10d8c268017086c0058c2a843b092c607421b8bd6099c13b826f043a086c5ec45eb8496304a2f4c24b1821096673482588643397419043239c960c8a27dce4909f50e9671583a48bcf38a41d244a99c4e12a2260ce2509510a5e6e482968503371c14043759b8a0dd42608dd086eb0dd46ee45e59b0a178e6b885e19abe17366a584c79a6a131611e8d2084eb33c413a427399de09ca136cced04d9130e674826a847b096c26184c519ce08f467b44c5898a3412261c4c31a2508ee65b823a84c332d413042519966094213cccaf0499096e2e58279098e32b412d8cbc898f131c66545cb992e172664185c798da171662b85c3988a132e61884b5983a09c612e8c0884d32ec4113425d897e12d4138826917a22ebc12e44b5896a2ff225fcb9d088b2dc45c3421f960a087a14ccb03043d096614c8259097e39ca12cc2591cf50a6614c8445097e39c2222c2591cf10e961d28e3b088a38ca1d2c3a51c8512a62548e39088a38c2254c3a51c810a5e14b84c11ba90a5e1ba8de085030a042608dd285030dd46ef427f84fe13046e7427f86ea376a13ac27504fe08f467f427f898a343213ac4c31a3509ce1398275047a33f213ac4c51a1509ce2618d1884db09b4139823d19f509ce2628d0884db130c68b426b84d609b411e8cf884db1314683426b8986345211dc23b04d6096c662426b898e334a130c29704c2096c6614261898e3342128c28104a2096c6604251898e333a126c27f049a096c65f424d898e3332125c24b04ea08745ea826c849712d46004227844e09cc135826117a5089e25a8bfe843f0944254821f049a089c12584ca8a03170c4fd44a390f227da250c6a314021a9c35486a503ae1284251442f9416116421744e39b2e366423784e289fb077c28084fc89c3282422c84e0885b10b417043899416110c1c4406983be01ec03445bd83be01b403445af90f20dca163c2c7141516b6328817b175a2eac2ca858f09d2036c4fa4035806a00fc15345ab93f619fc549867c823f07ac1cf810302de03f408f45a98c7627e22d2c42f141510de21b8a0a87170e2c50445a38cf627ea2d0c67913f51666003870a8b0b18f44fc4287850e280a2c1c0010e2d16060f789828aff))) (q (ReplayFast.packedGroup 6 0x43c2ef82208e8f137c1d1473d80ce074a2dec07b0b790d9e505844306cd18465cc82068967153430884db096518a64fc810302de059a312c1eb03ad014e504838b072a014c39e452590be21ac50b42998a4a0a643ea4525940e0a64706863b10861d1a134c5410751087627889f50a4a306410e8c2313f21efc5c28c37187230b461784c70b5a09a2140c2990ef21d246a085fb06ee181c31286290efa37e46f582811b6e36946c78d7b094a359a3a8c2990ef21d246ab8d671aa21d4243fc4f1183627e460387a5043a308c61b487d85321df243dc2990e8d21e63bc862484ff1d243bc827e86eb1de41ba45e989e217a213cc73104f109b6398826c84e71cc413945f98e6217e2125c4f1049521b6278821c843713c410d425b843e1cc4278825b1b0d08f62788731043e08f22e3c4f1043e171a265c4f1043e132a135c21f0e6213c4135424d843e13c4398824d1ac1097610f84f104b913a6278821f09d11196278821f08c909c6278821f04e1081e278821f040d12fe278821f097e31d22f6c00b0bd917ae00585ea8bcf0a642f3432385320c8a254c2990951130614c84c08c5f1d2431748698e9218a2433c77905010a5e3bc8dbd052d21763a48de88c971d246f545458a8a151c0e841f18c9607c450146c1839e07fc152402b828200ac0a346bd8d821af40eb431393f61a9c10542039412075c1f7873b0695034e101831281a3034c51480d090a31d043ca456f8ade2aa42b647e9931e1fa20b5c163149605aa426c4df12ea1eca039c07313f50b8650282f305c1163e5d6858f1755150e5b68b6f0a4a150c4fa4847940635bc15c83e69087386c70e84231c06381a420ce130d8a385241ecd3b1a3a349a41dca05094610b417280990cbd20e63b1876703a120d650282e50e5208b41b0483188f2282c4e889fe905b1d9449e477b92060ebc50442778dba27ea005c4f104ee002c3d28c188017092c00547499bc60ce46f244f1979a13c45e680ff179d13c65038501179d0a662788a091c6e1d24403421f9402087c3df89f5097a0a62398c73114061dec50047799b8236fc3fe877914011ff63fe89f4904f1444603482588020e2a411ca030a1a21642404215842a2822410ca0b08b20f22362c921123e075a1a0c3410d8a074a40fc7b902320b6240ec37f0a460a9a366c6cd140d20665038a010e4615840d28530902b080418582ac85df07441f685dd05dd204e4d689b9086d1d563aa8a04815302a40518528902314bc05785288e23281c50081d70d061c8c0d285608b1b145c388458b8b16163450b444d889a27d2407c9f70b0e145c297480d8616128c16c87770d09202e20183d48fc3282444b89ab12d6175c3f0848290130c2c4b98774900f25cc4fc467f93f61a9433f480593f61a942df8494900725cc26f87b2826314cc09885a2900307f40ea41e3940e078c212894714011ff64368a008ff727dc26a831a8173031405c8556863727dc291831a8fe71d040e847ef8b26164450b47ed940a08bc0fcc30b05b501561c5839303f201540e9464393f2190c2e982428ea335946be8d8f0ea11fae50082d903ae1c8c2b047e9910e14d221cc9ab0d9501d622d843880d701d403547e182aa1a72077c0ef021212223ebc64303ad0a5614a829308311f56706863b0e8e1c6670d8e1d067e380470340f38e32160a075c0f301d612223e9ce071c2d1ac663f86b119011f464fd86a70a1a089a223c44704090f9e6bb8d8b1b41089e4fd85a1153e168a107c2d9093a0f9a103c20f040e089a3e6c0dd03911f2e2c883148f7f0a64020821e8f57349c69d47a99c26248470a4341940601c415b83408f4b30b40bb8c2e8f47365c1648d988f43074c332803b0d8d0abe22f8201054a29bc157479f9412088452f83928f3b37d4703479b84ce09622c2cc5518b904ee4fc85d30b0a04ec34f46b398fe1acc64044219b2e10846cc479981ba074a08dc69b02361a5a07dc3e101f610a23cbc1ff07151e5638d8582882310444fc478f846208b40e7478d8f6e2abc3dc478989aa1eda3c1cc2d0ca230ba3beca091c060cfc3198e0b1c361d1a3bdcce303e233923bccdbf060e3702398cce30c9633921cdc39b0e610bde4d6852305ee046c34d477789460b9c26a89f68ea3187c31f86251b6e18a414087508d531a8c35447618ec228223bac4a30f6e137c4fb46cb8d4a1b2a106ca010e4e08323b9c0730a1e033206dcbad1756036c07081d28ee3153c0e8476183fe10623afc13309291d76235848c8d531aa450b455b9b1e3692035c06b0ab51d6e6d28db6809301240194759816a02ac244475785b2075c39c87bc8eab0bcc1a147538d4e16823a8c6331bd61d1c3a7cdf90e9b382c70d474b8e8a25ac3de47499c6a104471b47478bce130419084fb04ce0d9412c473d84ca074a398c39914291cbe35381d68e5b043c1c5470f8e1e2822394ca050aee299c1a1471798ba31ca38aca0109722534389c4f3155214da296c5070a590f6e26f83da8e231a9c34d470f87320ff41c9451b8d4e146c34d470d93ee21d44fb852309be14a2385c425026614f2256c4ad04251c262e986a50d391c1e0aa811d0d391c162958a9707451c0e50089470e031c9c2c4c539017215821c1ca03057a0ad42868382889b12dc2c4844c8dfb281c4a388850dad1bde4fb85870a32) (q (ReplayFast.packedGroup 6 0xe2a4e6c89f1a6523a64748a091cae26dc72c48e99cae118472c45eb988631342f544e798f2139a284c9fb0f821f1c16c8509062e0ac2166c10f08c223a43cf42b1859a2a14158475f82aa1d7a18bc533062e168a082c0f90209272650187211339271e505844308612716505845d1313282c4c485a49387220c7054381929a0e0235cc12b0d71172e2e5827893831cec3dc49bf855628dc15649bd85d60a424ddc2db13e90b8e50282e314d215da4dcc611135f2db404e8b6e9347328c6aa897d1343195469f499d9406218c287848086cf110c192836714a210da4cdc477140926563b5876d03a1263e0e7807b0549263650389470a79262653a8434930f1b0c1d1498592da221449e477d9412199c100877c930718842a7498186962acc24146db8dfe1b6a312c2c310a618924bfc0410abd22761288c891939102e01c839d0e910986205889c84a3192c128423b8c9617c463c823b191a17e4650860104c20ddc32a86071a7e22b46aa86331ace234443d42798c9609e24bec64b04c117de32585f692ef192c11d423d8c9608f2126c64b049901e622f8079054d189631281d292df187437c85a892d307cc0ea45578b4614cc2ab80af062d259e15482a70946034c3de468d8d1a1a3c29749639c02282413a8e0b053218ec6fa887b1be2108c70d495f887a110447646038882081206ac9f500760352252c10b072d00e6156803905490e4e6938d41094a17ec6b386031af6181c6c788ad1b4a18cc433839310f5257644888ae92b7369431f895989d6360a2c2cc8d09ce13b42c249578ed2274421b495193f612742d5494f8f461084001839c928b280416c84a7097218324a1c2890ef6074a08cc9f909be1be408c47d99a8e1f646a4493f9bde37d23eac77b0fa91c3638686ff13ed24c6700837d1c0524be70b8e19084637c42f747139c263854488871286d303fc1b447d585121f52495c51f0a5120964128a08924f28240858880924b243c4b582f49247248c2a7492192422822491c10f0bb217744fc8a09081e0e2a490c40f05e9192e65581b71951086e325821b1232308a10dc21b187524666168c2f1836293c60c47139c261c4c70a490f882224264b58a08920b11dc3aa48f9940e170439388f78a622af421248f58b2a166c0eb48f393ea15044fb48f189b607422bfc523102107d60fa81d485eb282422d82f48a7f281c2bf8aab0a7d23be2a5854d03a123b60ba817114292366359834291af282410a840f040229cc1c648d19af6386c6c78e0b1187369443388829167301c2d88c3718721e9460c84c6914738044748e02913b04c40eb487993f2084420e486993f2137c32e472b8dea150429746998d4e1a94406468b9b42368c2758d830bc115e650485df12da15e232ec9f90dfe08a22face17095117c62fa85f118fe320463b8a5318d107060e081ac844b152c2a682248a8727dc5cc8543040d119e33b82e705b219742eb869d11b62364188423f8dae281c1f784671546267c2a4823f0e56075c345828e87af02041eb469393ee1a64349462f90f218ba14bc2970c5d09b614b886884a30944136424b849630ea325c21b187918be325862e84eb192c6fd427384e61cc413a8d308ddb09cc696465584e634aa329c2b91406108432a865309c510464be8410836f27ec37681b713e9015602a8a08912f024c4594851811a228a33cc67913f51de643188c2848b0914504426993fe1be413447778ec621423bac30b0ee91346185877683c707840f143e387c627fa1d5c5070cc50d3e44b8a0b110a22741a78a06811f282422d84d08117023c045410d9c26385408683aa8e270ee43bc456f8ade280a0b5c16b13f118363898a008a2b16dc306854e89ff145427f86628b6317a42d848c58e4e251c29c433386620ccc0e748c38a1e22f2460c4b70abd22fe21981d4917b1c9c4cf8816917716dc29947e98e4e28023f2ca0b0fca26a43f448679b6e219a45bc4df083922ce4598a06916b27e4379817891670fbc2df857e915f16e42a7474f86560cb40e742098e9e281a045c08b010e0bba04ec09d041227d2373c7270dcd22b643c88689157108c50448a784e211941f587a5183121766d0837590ba36d41ba47d7922e3852323c6470fad0086010801f01b627d42c789f6914b1bd44fb475b9b1e1d6c43348a388d61c7c2c148a189ca280244fcd4714d635222f2c5e504fd225626f87b68ed311e45024449889227ea122c96b0489034606889f48e9f17044a484248d671da450040df8736036406f839c8d6331a42768c7319110e4e325874e80c70e2c031839289cf323c2738c6918e50d261a489f68ceb0cc433a43b58d621acc0eb43ab875628521d8ce131c2a0ec41da489398fe1af4640477987420edc50481d3121e1de2446cda51c3636dc70588671107192c6fc48819412100c1c5486b9412100c1c94289875a240c50441e9940607a4144485f8552297415341f183e22802144ca03051e28cc14448438dea1a5a10cc6df0a1e1562039c07304311f56362800303a51efe00182c303a51df6083838a8ef3000c0eb47438e86160a371c1a301ed161e4a387108a0303fc0a241a38dba1b8c0a140ff81fe140450341839a6635446a984e51a3e1732067c5610b12068c0eb403d819a00f4067417b985a30bc0bd818303a5118e2c384628e93) (ReplayFast.packedGroup 6 0x1312521c6f9116d29061f585c4945f21a44fb4a2598ba1e6250ccd971b321e8c1d344638a2e118a312cd291a750e9e42c8624842327e410883a693b717142e549af9b1626366a88a0d1aed22be393898c8ca330b4617817b03ce19423cccd8318ee1614650897d0caa31cc64485ff1a7e32746aa825113e2349c302874d9a761d4239ecc9d04a113a615680390e7907ee0fd81d48907269c241427989d209e23a4c63311061afe3a6887a8d6f034c152468985b22862279c4b709e51a1e4428aa712d61232321c33909f712345034487856a1d5c0eb82d9155e1c842bd440993f21bcc32142dd85ba28121e3ce1313b638521a2c0d30e910bbe26b85a8842735e46c5868b09f636820a1c1b30285063e2ee88ae82d70d1420383f913fe28bc504896313ea0f141de83cb079a0f1c5028a010eca0b6c251830913ee19e40b586f513f619dc34380930fc2175c36583470a2a26dc28e89e5086e088c21f8a1511da06cc0c78143028e010407f81f31136260a0f9c8ef03a2136c109418f8eca12cc177416b94120d142048a01140a0f1c1e5896313ea28bc16d89f70612128c3b2840707f227fc1e2890f08ba27ec24383111006133426a816b068a102450283c70796258c4fa8a2f05b627dc500890f0946121c18884db099a1d943de89ff078a28244fd845d077a0f340f3850d09fe0fb43bb818f13f61d9436e84b31481063e01989d113c219ac22481d503e6199427c81110ade063c04e8904831f1adc35f89f70d121bec4e58a2482d71a1c28a81eb006627444f085a50cd6279421f81d5037223b450a81f302d606cc0c781c901ae1e6233cc8990eed13e62d185a1036e26ba243c9ff078a0f1c5178a0514120d1450083cb12c627d416d89fb13ee0c242518765080e0fe41de83cd01a6075424383c5145e27fc1a28a0514020f1c1e5896313ea0b6c4fd80d303aa0c2420383bd079a143427c83c5078e026c4e8866a89f324141a182fd05f613e44e889fb13c219ac03e8449006e23b40d18678890f1a1c0498515020a0d841a182fb126e1d044fd89d113c219ac4f2844903ba00dc50a88ed034606cc09886c70a0e121a51ac727128e28d2520c1d10b6e255c22480f68a2b145450345b38b6617444c14105830a041223ec47d05d114564cf86fc890f07442e88514868b27fc4fc861d1412258c4fa83cb078e243c16d87ed094627dc26f81190df225bc1a2854b0a9a121a1a2c4a3074603b405f8a0109460d1251ec1d11477147c1d54a398e4e251c4cf8424946f23bc076471f8e3e281a51ac5bf118d28ce2e685da8e871c6c3a1468788121a1c26a82e705b22802343c687140128c641f856e945f282c4e889fe945b112c4f34a2b86ce282a257c9fb133e12ba513cc7f0d56320243ec9f710ea148c2974737843e09ac6c184eb0bc90d967008df710fa381c1b240f38e6e03ca50ec4a305b50d9670e836493bb0dbc1b6844913b9209e393848087672a941d946e998321ba44fc4619943a28222ecc6190bb2257238fc7030df91ba612e88268cb71c7c32d46638a1e1ba225ec4bd10c61c9c29c45058a0a147c3314a25862a2802511c87710e60d7a510c9d113fd287e3d181d30587365c1618d98904f0fac413827e8767025404f83b28f7f365c6cc87a30f7e10822c1c71f0e82160a407c10f10f106060c088e88ca3194432b81d688c7027c04b84630a562a2c40743b394120fbc2be83b30e76175c0eb4a1d936a091250dc0af017e16a250cc60d096e129a509c8730f6d27be4f781d6857f365c15f8d9893d7241c4868a16935f03fc0a345798af228224b1c9eb13fd24fe28e8346925f1b2c10748e98f722a2c3de48a78f9e075a21dca0b0876113c21b479b8bca087c27dc2b91ad90d96254832309f60c841b2879a90fb28247008e07125d1cc61918e17064212a43cd864b89f60d92308c43b087e2852278c9af0c210e4e6ae88e9072513164748962853323a413a829910fa24fa13fcc43135e229a10fcd5d135e310c325827f0e62087c27884c51b6108ee6ae88e90475284647482988ea335744748750850335744748280941f23a443e487b91d221ea2edcd5d0bb518166ae860486ef35741bb425b9aba26bc621864b04b5171e4d78c430b8d132e4d78c43099509ae6ae8c43135e192c135425d935e0972274c9af188613a2232c9af18861192138c9af04e1081e4d7820687d7310c1f544bf988626bc25f45ed988617b2005cc430016313c633432191d20c821b2c8e906c928366ae8d6493fb310c62649f39886312a4f8cd5d1acd1ba643186e893d727c44fd89f70dbe1bd44f549f18a8227da4f7c73b0d0a2a2c3dc49ed93ee1bd423183e587ca14ba4f5c93b075127a643a84d50ead279e43a84db0f650da6105836893cb282c21d8451086d063622189e2817302e415a81d7031a15c24f1c36f06f210da174c48505d20c522abc4b70aae1e324f0ca0b086e294421849df8a82118c2b142bd82620af218bc19f062d21e64fc86f909b221e2397c6a50e5d03d607c80f48af326d42bc43698b4616ac22483688817102c20e49dd81fe14ca126c875100501f65038a0b087610dc03e836e847b310c6ae89af047a176c4e6824c93b7250c0f386c493b3117c49349d789be03b40bc44cf93f2137c4b985a8895b133c25649d58b9209424e9c33907da)))) (q (q (ReplayFast.packedGroup 6 0x1e647098e151082245c0e0858c87f7097c0fc43178e4e22f42b080cf0f8a140a168c9470c42188c4ca8a748593243c19c831f140e251c3b28a56856327fc5478a0500b227fc50082c9140e27dc22c89fb07f627d443186df0a1e150422682b1062e255a164c9f510c627ec36f850f121e27444cf82d1128e282c22c88150eca295c448888f0a8a1564258846b02621424164852c89c722e44588a568853220c507436b87360daa1fdc31f151d0eae69d8d2704a232741d3c4ed19110dbe4fc8c1b0f4a08f20bec17d11d10b064338375052e0a6215dcc2d185e05ec0bf82bb05820fea1b5c61101050d3e269852a85a3198c536877885930dfc4b341d587d616b461740a3975a2eac53080da8107281c1b78a3f06d501664ff8a8f13ee028c22e8a05152226f44878a09140227fc3b28a55140e37c47008c0710da086c2f589fd18a631844fd8d831c4627444e58aa7139e391c4e28daf030a061c64a84671a66139433c80830672226c1a789e111de35b422480590946150c45989f318ba07544fd8a9a83ab0fb40f981dd09b612b402081cf0f661edc06988c90e761f143c3878103aa38544498d1d08520b4416b823b0ee6138c0db8aa080b30d3c3b282db00b227ec28383ab09fe15bc1bf82a50552034c42b88e9062a23c416c405987da07740e78059054a066a041c90f13f628243b289d1154e295450389c5030a061c2338679180e21b410d85eb13fa314c630845d192a36bc72389cf139608146f88e011c46295c4a082c90946020c1848543116627cc62e8a9b0d6e027c4fd80911126025c210850d09ca34cc6c186f503361cbc28b83a70f161f0c68e81f30bba1a844d38a17000e1b642c883b109ee14ec3ff823a874f145c04f80910e5e0b9c4b384db09de07442c985910bba285c4d386a085931d9452b8a0913a22a9c52a8a07138a06140c38467042219e422e8aa905b6141c1d584ff06fe018415282a901a601644748361039e1f1c3bf87c90f0a0b642bb82e1005200dc013857103d60b241d387a10cca02f402d4aa9955214340cd82db054a0aa4069805910b223a41b0877f0f0a0b842b84aa994ae12d447480d3054a066a550c6f11529289628688590add23c636c81308fff1ffc6b646b78946203425a85b311e20b9a25ac78b05b216cc0f942118cf2295450389c5030e11744fc86f909be0bc420e8211023213fc40689f909be1be41d584ff06fe12d2108c21103e6289433c89f90df2137c17888ef023208440f981dd095a1e4c3c587910e9e27bc4f0850d0d6d28960ee8a570e9e0d3c46f89e111d2207c22487870f0203ea35bc449088610a225ac6b7103d119e3c781f88357034c47440a393ee27fc4e789cb13f62804502876514121bd454d80a307da06ac251830b08cd06ae4fd89ff0dea282433b8a01137a2a443b28aa71536028c1f68899113623bc256838518a636bc4e88e4718d213b44878a551c0206ac12f82da835734cc2728df11c4606ac68e446789b6119a0d5cc0710da086c2f589fd18c217c463b8c8d0bee17e42a18c95116627cc51240a393f627fc37a8a090cee2a6c5538a01140a1d944878a570356128c185880d096a16cc0f981d10f16028c3db41ab93f627fc37a8a090cee314c5008a91137a36bc4e88e47139e272c603886d043617ac4fe8c610be231a463b84ed191a17dc487876514aa380471182db15421bd46d78e47180e21b410d85eb13fa31842f88c7709da32342fb890f0eca29546f88e23013a150c64a8a951166328436c89f312fa317413981ab04be0b6a0d5cd3309ca06ac3cc8d1c95430b846b68d1d0bf2097c69984e5192a0f9c4f984f111650f9e300837718d231dc2768c8d1be2281c7008a091b0631743588ca312fa195469f8d5513e235ec6c7861f115a1e6464e8e131c2a094448883b91a4e1efc69d8da51aa2219c1f341ab870a06ac3e384d5142508161f4843f05f606d41024a9f913227e42ef8a9b10f20fb24dec8311409041604d8104876f35b47098e15070a0bcc22183b9076e000c4de807103a52a6e28e83aa8e3f281c4cf871e952327fc54889f50a8227da548c9ff13f627d45488a968f2b188411189950f290c5e2248443062d2a5e36f8a95954e0ea2548c6f513ed2a3e4e88a0a951b19dc36581d6935726dc4d58988951313943cc45ad980e16b2543c94713092a0e00288f4820b0d843a781048b1f2e0c4fa8c0713ee2e642c7827e8407048408240a5941627143358187014902560508095013e080a1f3c4c5141a0f9c1ba4a81805a03320a1c1710285243613a8e0a8357384c70a890d0356285a53fc54113ed271e3a789c6914f351c6a487d9114d21363a0884c94fb034c1524a5d93f2306c3d284ca913f301c4fc8c1b0f4a29720c1ca0d113e060a53dcd3b14c903965d680e5175529de33288ed061200e253ac46b14ad1d3669984e50e9906060d2818094e7037406f45ad87d609fc2d68c2c94e3107c52b4a6f9b4a35dc4338d8b052e217414c4a6b994225f2534c2c9074d299e61b89f2888b11146174a659aa22832531cbad1756036c4298a6183d623d252fc24107dd297626383ea94b71acc0fcc1f91409296602085388d13218c3444a57954e24f252ac947110a2a9c49e4a4f90ce3684527455d8bae24042df86a50ab91d26433874894a70fac62f4a4f86ea) (q (ReplayFast.packedGroup 6 0x26543a181d082771d3c4f0410587d6170a03cc885140d01664da85230dfe177c34b403793fe2a3c4fb89ff13a2281409d82b10422325402c89ff14020b240be8a07081e36bc2728d33081a29141fe87690eca116462989fb1c4600dc02c845913fe280450282c90ed205f450383c9086e112409d840f05a21d944fd890f06fa0e1c03c850d0a0e1bd44e789cb0cf2041444d88e107da23bc0f988e909b60ea43c387810f861f1418886d907c2128c15d8a16820b273c4e5867914ae107c4a086b7096a0db415682a511d203fc1bf88eb0a9e23bc0f981d107521e4c3c880a90db20a041f040798ed201640be8a07140a11641e4813b081e28041588211070e19e41be89ff059210dc22485a513ca10341fe82d1040a1d94487856f0dea27ec082889b11c223bc47483a90f861f143e489cb139e06dc36c8a170a06215c16c89bf054e01e410b81eb061206540c8866503a61f3450a410593f6295c20f894b1282273c4ee836d0db21b3c07f85a10362285c1748873109e069c10e8966806f0d5c2d28187086e05740a883450ec20884335810501a600dc40186c7094606cc2bb82ed0c210d5e50383c91ada301c436821b0bd627f463085f112ee21fc4f98c5d09ce32844be82730c020ddc7018e47067e37c46c18543113e170c68e86551a7e0eac3a8434586a20d5c15fc1471452051215dc85705590a064398857142d08761bf852e842327fc4e889fb00b227fc5028a010ed21d94168813b081e0aec2728d3302fa314c711840b0ed201640be8a07140a27fc5008e47180e21b410d85eb13fa314c63085f118d231dc4fd84ed191a17dc09d840f1b5e139469982d10eca0cfc6f88e230422143427888b313e631743588ca312fa09cc15f86f51536243c1c386790bbe087414042bf9c0632543cc8d1c8423016409d840f09be05440ae876902fa281c5028459079235b44ff8a0105620b2421b844913ca391c2728d33081a0ff416882050eca314c4fd8d83121e388c2b789cb139e0afc37a89fb1536116448783870cee19e410e89fb14ae1adc20f8941055a084427c42bf857e27ec20f894109f21aa424e8a12857f32541a2846f057e285400381b3062a1b1c128440b8726301c436821b0bd627f463085f118d231dc2768c8d0bee31743588ca312fa09cc5038e471b5e0cfc6f88e03192a1e6468e439390fe27ca15dc6f51536243c1c38679055e1bd433b8a57096a0a0447588e8855f238446e892f11d10a0637a845914ae1adc25a82a511d20dfc473869684a30104306421d91c223744748709041d084642786a882770b4450282b102fa281c3b48a011be201644ff82c9180e21b410d89fd18a631844fd85eb121e0abc286850f043a27cc62e813b13a227e437c8765067e11646c18e231c8e0f242d28d6d030e061464a8daf08ce34cc10884e50232137c16c8e03083a207c3ba810f01a60884152894f03223474205413b93fe2744603886d043617ac4fe8c5318c217c44fd805913fe281450082b102fa1da416882af0a1e08744f98c5d09ce17dc3588ca312fa09cc60c84f1098e2a4c28689f90df21d9450382c908b2360c4878e231c8e0f246b6844d140e11641e48d6d0592169472384ed18d227e437c82050eca0cfc6f88d83121e388c100830b102a04ec15280391b3200bc15d8d1d07d619542e285c904a2349c6d7846707260a0407c8931153e29c41b6444d9a66139408c84df10d2107440f810f01a608844a78c950689102e63f823a855f0b2448789d108161d9422c84370892281c1e4856f0b4a27ec0cd82af023212644e589cf09ee289442a86d9062a259a157c30b055d102e22c89d113f21be45038c5313f6360c7118e47086e0f242248d6d0ade04ec69984e50232133c43489cb139e194c64a83459b5e301c436821b0bd627f463085f109da31a463b8c8d0bee37c45038ca112fa09cc30083770c0e22b4507888310ce36946c78d7b13e2355469f86ed04a23274358854318ba0c5e45989f2827727e4100830b102a0a94512885306fe04ec0eb800309a6102a168caa713fd07066a98a0c82fb01644ff8a01056207044fb894713a20b2422c890f0eca295c4588769086e0f241b1835906ba243c4a38a57111e22444778a5513f6267c22c8a9b0dea0b4423584ad062e07cc020817d0a1a0d1454a81b7027d0d1626d86f513f20d1443c41c193ee016450089ff13f60ac450281c10e4e251c4cf89d1059211644878a9b0dea1da42d28765030a061c0cc819b14aa295c448888f08d623bc0ee84670cd61b040ff84a309b6088427787b683831c9c4a389fb133e0b2422c890f15361bd4168876514aa295c448888f08d6272c4e788ef095a0704286844d07510706487894713f62a6c168876514ae224444788ef0dea07041d44345868a207a0bec9fb0b4215bc24e817d0e5d126616c88e912ce034c13e82a50ade128c42984990f6d13be07686cd05b111364a3890f0db219cc29886c5062e06040eb81191236106418a81aa862f243c207880f0f3d070627889fb133e314c33f89f70dc21b64603886d043617ac4fe8c610be231a463b84ed191a17dc45989f318ba1ac4651897d04e637bc4e88e47128e243c7118a9b0dea0b443b4876514aa295c7018891111e11ac4e786cf095a36bc64a8d1d062e216c27281f309b61e1c1fd8d330f6e) (ReplayFast.packedGroup 6 0x28042728d331a3a3254603886d0436002c60c8c231732081c263857b18c617c4190860118d231dc2c28a6b0caa34fc6aa85c9033e10444ff88571b0627dc42a8e4713f227ec6298c5d0d621cf46938d3b14ca16b46c7861f0c7e198c0cf841113fe28044fd89f913ee137c37980fb13fe18744fc40fb8232107423a8a0504d227d407d885f09461dd4188820f02b223bc34746639c46187443482691b5e2e1443381d5052e0a6429686628d1f1a3c2944879805e0a9242fc963079626ea42bc7e302fd13ee19c84fa90ab067c4c5868993fe2744505439b85da0e6a321c9890c86169227dc31f09f5186e42989c88aaf10846d044f998ba1ac2245ca010eca13e21fbcdf1140e183c6c883f6833f27e42458a0b033e27ec4fa89ff0de629fc2a1448b93a227fa1bcc9950915020e503831f08860f241bc8082831b281c18f818c87ef22b41fb452d98d21a2227fc29904260dd226ec5170d3d07564fb8b9903a9067e0cf89fe87ef230c507419f94021d943b483f703f2031c01b890f033e27da1fbc0c7006e243c12f89f7033f27e437989fb0c3a093429688330a35031e063840302d502e64fd876313ea143c431819f0dbe0fdc15e80b90aad101629186f511d2127434d43ff8c6635dc43d8d911119031e0638a0087ef13744fd43cd85b2186a1b4c50f0dbe0da2063c0c702d50dae224899313c105fe4fc89f709be21d440b870d08ea23ba063c0c712c627d2063c7690802281c19283dd13f628143a883ff07ee27e4202820507960f343b282db0eea128c18487c106d627dc26f89ff13ee27e44fd861d0df213fc063817f0a1a03bc11347518892264c4f144018ea21004201816a90a3197c1b080689087147429443db90ea0f6a41bc99f0ec5205e37c86170d7623bc495480f8dc20c52296c9f90df221d426f8178880328043a88769106e14b441b8a010ea21da44fd899f13fe0f2c200452d941210144fd89f913fe03ec1d2852d09b22a6c4fb4401880a100407d89f90de60b6c25189f709be205c2b780ed013a1d523b1c50d146115be07880eb0add03ee4fc86f30d660b6c25189f709be03ec28e854b0a5103ee4fc84df0ec6203a067c0fb019e0f8241bc75112c627d240bc9f90c3a22d2407c8390d7611d23ffc31512fd1f7e16c868509aa0b9a3eac95311f614f23e6c6ed1a7d186e26b87b889bb143c36f813089b313744fc422993f21bcc30d84d904511dc635d87708f972a6434f467d83a219f42dc84248f271cbc2d547918a1e1b7c29945c38b860e9a26ec6bb09ba07423bec1b70ef90b1e0c282c68f0f061c16344dd89ba1bcc11442678e5e1a0212cc26704b10ece2808532812b28241d980948efb27fc37983a88ef3219c35b47739436075a3a8ca0113fe251c01b890f0ea2295c447889113ee148c37a88ef10ea14a426d846b147627ea3b3c6b10e791d4e5d688f517551d463b28a00896319343278a16869f27dc4fc8a1b069d02a64fb852310ea02a40f9421793ea218c25882168e9f29e421847498a1a03bc2d0472b911e144a134c6df04d11c8610384c68e1334fc361cd550b291afe69f8d550b92181c35f45cf975a1b0c5d545b5912216d42e789828dff11642d246c194ca07043ec85cd1126172a35fcd3b0b2a29946c78a6e8d6f0dd414c468993f6314c27689da8cf337bc2f7466b9a3a1862331c5cd06ea176c109465b8a1a1d4a1b5c36b140d188e6c88da48c33130c2728a64888b111461646059c261f5470a4373940a0c2c1b945f998a608f22fbc013001e1df2231c46313ed16ce44d85b284e717dc13945eb92ee09ca2e8c5f70bf10c864bb85f884cf0c8413345c993e218122d6c9f11af916564f88d7a8497092c4fe421b843627f22c1cca312f915ee61c89f288c3118450489b6835b167c2ca859b0b3a06b434140b98172280a2b8c9c7141506c60d88a0a89f31a24500446788ce2812113c22709f1156642f896686fb0df4502454f944a280a2a1ca9713fd14b644485828a271f8c32d450993b228221b3c367141514164828a0489ff25bc4fc44f18e5627da277c097112d02260448850896b0c7409283dd1015080e1968202840b11c4102418f9116063a259ca9513fd12663318a02890b07644b4430386062822226c7670965084e10988468817183c456840a814b28140fc8231014905f61f6817c85a30b444fd440b9aee36446d285e3149d0b4601b8a09140227fc48782d11396273c4fb86790e8a1d9443a88e913ce28ec20587b30f8e0fb42d989e9056a14642868485106e14ec4d287ca8817279c51e42d1940a0b4412f883103f10fae390857b0fba1f6c35443ab8bba0ba21c3cbad17562a0c06d40a5845a02921bec2f30e510d5e4528a9485a327fc4fa82d10a8227da168c03713fe280450489f510c60b444fd821709620fb428289f685a32804487876513fe295c4a0894b006e28244fa867910c627ec10b84b105a227d428289f685a3074416889cf06ad0db64f58e1486af27d4431850f042e144c25b8791056a205c4cc858b13ed0ba6291884283db1f7c0f642d1941217444c0813313050b2650485dd0c310aee0918121039d0ac64838e148503325439e421d9912275210cc6331aaa21ec4f888d0842f08644fa4211940e251c39384248363110c4f041a79b4a1d220cac7451459064631986be82fb))) (q (ReplayFast.packedGroup 6 0x37bc4428e03112205b46d78a05086e11247238e230f4a27dc5cc88ef040e16c45338c5d07ce347419c89fb09da31a4603886d0436314c6308c77191a1e945cc82070b62299c62e86b10b061954448816d13ee23bc37a8d3309ca002c2f985d10c0237bc4428e030e4e10dc22485a5081a391c6c181df019219fc1db80b5036e32540c485390e7a04840258e131c2a349c1bd807f05121afc53b814913e902d60648def089214cc4548e1501690f9e111846b095a325429c8e15108222a432d43c5921e27fc003807d083e00dc52b8daf10fe262c0748e2301f61e946038d1d13f613b4634886d0436314c6308c77191a002c2f985d1140e0cfc6f884e51c8e34cc48789f717321bd410385b114ce31741578e03192a1e620a4ca5902910ede231848a816b27ec2768c6910da086c6298c6118ee323400585f31a3a17442728d33121e2e6405a82071c0616c45338c5d192a1e62074c007006e01f420f89ff10fe03ec4878a5702da28046d78d1d141222146f88e011316391c71187a518d2301c436821b001627ec62984ed18c217cc63b8c8d0ba227dc5cc80b50dea081c11183ed0b6203a433b84ad14ce0e1462e8c950a710da669f8224816b28044fb86f50169099e04985bf04cd0af64a3876514ad01f64fd807d13fe27d453f89f513ee1bd42a142259b06151210bc9f50a8e085a03ec007121e27fc07d822500fa103c5048a0114b629520aec5410a8502a64fb86f5015101f60ae807d140105763b28a0082a30c7c4f2407d921e27fc43f800700fa262c72380fb044a27dc15e87a5180e2e6410385b114ce31a4436821b18c631dc2c2800b0be21bd46d78d331c461c9c4a384e514ae05b444889fb18a623bc62e86b10b0609cc30082f71b06347432a836909ca34cc3d28c070b62299c634886d0436318c63b8585001617c44fd8c5318ba1ac42c182730c02347432a8d3f1aaa17242598c950e7a349c69d8a650b5a363c30f863f10ce0a5c14c837504261044296889f02ba05421b4cd1d09ca296435f8d27192a1cf20a8c15103450bde414882b08090af63438a00844b280407d8225081e34cc3d28c071732081c2d88a6718d221b410d8c6318ee161443f89fb18a6317435885831a3a195469f8daf13fe001c03e8a07063e262c21d83fd081a278c21f85cf088635b400585f104e613943008e47067e37c471182bd09ca34cc3d28c071732081c2d88a6718d221b410d8c6318ee16146298c5d0d62160c68e86551a7e35546d789f7001617c4139860106ee1d9437a8e23121e02d444b80e91b0632542a1873d170a349c13f852d0d110af615e8c950e790af67018d550b2a34741bb8d331be2349c2a28d3b1b0629942758d7707ed08964fd8a0113fe01f44fb8a090dea08943f187e70a4626d411186970bba0a6c4ca80a8844b314c1fd80fb0f4a301c5cc82070b62299c634886d0436318c63b8585001617c462e86b10b0609cc4fb8a091b5e21fc03e800713fe1bd433b84ed1316391c5028e011be2281c7118d3309ca347464a82250a7106366d78c6918a617144ea8d271a7629942d6860f115a18cc43d8e1b1c16220c4338da51b2235e40c685da844b0edc1f340e98dea15341f68a5712962504074887710e615d435484fc81d31bd433b82250fbe15cc2d9831102b223ba05ac9f70cee039c0748347044a0b6443b8873151627bc2958597016a18344a589410d52285c4d3869a80fb01f4500418d912617320a3c9f710ea148c37a89fb0dbe143c3fd84f10aaa0af203ec07d13ea03ec003816b081e00dc4fb88750a46243c4ff86f517321394699887f080227ec2768c69180e21b410d8c5318c231dc646800b0be61e9403e8b85137216c45338c5d0d62160c1398601140a051c0c68d6d06ee391c50382050eca36bc18f84eb081a0ff4711843b0ea2173c3b1827f0b8a27543768d3f1aaa165411283f71aee299469d8d29192a14b2112c3470fbd051e4e889fe815f26b43b289f70dea148c43a82f7044a1634408875680fb001c07d816b081e1d9443f840113f6243c4ff8a07063e00dc431807d0dbe143c35286a7093a27743c683a1090e12dc0578a7f0ac5031e176830905c5001e1de8007140101f61b489fa800f27ec4ff80fb114a281c4b189f501f61d941e287e1121e27fc4fd887f018e100c504840707f2292c03e8a05040a217c4fb86f50cee1a64184880d11da285404980a10d96001c0d989a7136226dc3638147093e03fc11387930ff21fd437087fe914b1d942018a09121e22144cf8a0510be27dc37a8677101a240451a489790561d142024893992a14b23f0ca01140a243c4ff89fb01f6100c504876510be27dc37a86770fc22032446c7651401222e62e853890ff27fc4e88a0a90ab006c42a48579576267242ac019003a1e823f4cd550b911e6e18485768d7f1fdc3f88d6d1b321afa3a6c5cb09da27ea12dc25b0f351a265008d1d0c3210442d682131b1e0dd430f863f1bea22b44338883142105ae0b582d08b8f27ec2e386888d1f139468f468989da172a331c50d0b4115165008d1d09ca349c6aa85c90e9914e66998c6914023474544441d8fd214e207dc0fb13fe28244fc861d12f228ba0fdc22d03f5104669984e5146503ee344876901f5067e2a2854281f727e44ff80fb04be27ec37983fb06e627d404e854281f7) (q (ReplayFast.packedGroup 6 0x32323ccc9151236285a3a1cd3309ca29ea360c7430d810ac630482b08c9f25cc0fd45918baa259432786408a9308bc2a4406780ce20720e2c3ef00f9051e0e28591028d0dc61b88a0a8f2f1d943ef42e9853a282a0cec10f033a0ba23c9c9d114151e4605987bc8f131bd4291811a8ee7282c22d85a48a931acc3b9453d8a7a2a8c2a4418f8c42063a382c70513ed07ee45b89f883c307840fd4787917627ea0edc1db12d11dce52a8a0085ef27ec36e82f68edf1f24500476382321dca2c3c587140d0d06501844306811d46481853e8517280c038828a874703b41d180c503ad1d3e3cb8a088e872734532472b89da172a34ccd3b14ca1a646a447099b2e298c6cc470788ee2812380c4a305c503c607880eb09011bfe4fb887502050dc622c83708a77143429d45979132165a375c6770d96083c4f7407d80fa282234bc96b089624f227cc9fb18a613e2209c46108b2104c34b451b8a361d5a373c96112e21aa2372c10f0d3d157e555855e864f027450282dd05e623ca0e7c3f9080e285207ac1cf064e03d235fc5bd039d1ac63e387888d3b11dc29345838b06281229ccd771b22187c45686330a7221ea34cca650d821f3c6a346898572368233ec76f0e5519e6505874f086919ae087810b0d2d0bc64fc84df12ea0bc22b1c4cd09be18a2228ca010ac615820b7ca0b08ee0d9a004c30d00110526228814881fb03f40b782be88cb0494405409f813e025c3a989f68497092c616821b10da301c5268c2e848f27d4020824687e716241f94405844610121d3c465074d067e0cf89fe879b024c1e642678142099a32dc81713ed189e3c989fa86af02741ab4195933e28d2042c08503290ede1db8a0887d70fac5004155823a0552081c10313ed031e0638a0489f70cbc27d426984d227fa305c787141517de3ea8a06858f0b1c50545dd8ec6280a2edc6ff1415170e41b8a028b2f1f8c3a142ff836a0bfa118c7cb0d3906260c489f6809308c4024442d8fce28ea0bdc2fd0859006600e801902f5008e011801f02f5124650483c5011d02a605481d081df03b407786cf0b4510a6305849080bb281c6f88428809f282422f841a80530174014804e893f118424f458b8cd628022c2ca09072a291c1c845838cbe14120fac3250dd5037e49987b681af037c53980d7073907660ec81f48ac72a1429b419592d606520aec15d13fd058e5248162856f0ce4192831f121220b2145c2b7051514d64c885348a8f22fc0e74545815e27fa2a1c6a909f914e670d8e0b1106219c296c2b91b490bde17b89fa8a4f11244c889e089a321144248a16897f034c3a282a6896f11dc50243a7874e1cf2256cda306e909de03982770a65129e0d981c88917059c087816507571bd434b437389562822182c0f70ebe075a17fc305075508e61b987db047103664fa807105fe0364065448798ba31e42c2444790ca2802202c44b03e500e61008038880322bc5034057899a137c02b43fb81fe06dc020862702810e9e4dc85e91846299c62f84bf074e27ea198ca0903fe0cc428443f78976255431643f593ee162c27840cf90ca0bcc06743f3884a14f409984a686d334cc376836887d71f1c460436d86da384a1f4cd1d08210f9e191864b015e09621e2c339063e084217ec2fd0ff90ede1978880868728141b082f306850d1e1a38a04876b0aa425187b287570fa4223439f932a02240e8437b9c0637dc7038e1d0646096432584a902da19e470c418b8316281a1b9c6a90fba08e20bec29b02f9015e02b816086970ddc303415582aa1f2c383434786c20d0a17bc507095d06360c68a0485a31aa434e42b18c8e1902157c70114010a2650088630dce28020c5c99f0315093e04982178b761e4a0c6c22f015e27ec3f68373013a1b94500405780ae059a0c5ca0712aa23e20c4c527153a1222032ca09021621aa02fc06500be0e320b6ca091c060cfc3e9412f853628f2064c12f019105ae3d28a6682a31f5c709414988ae28520a3c8fb11fa297a096c99f0cf9040e37a824e81f7282422c85f681d32824081839f0f3d039e1588e12819304b40e740b98f8e134205acc5318ba170c4fd40af8ed2274450540838f2227ea040cd330c0217f46a38d490fb234fc3e78655076a012e6448582800f001c3b4804a80fb15f4552834a809727fc4e88a0a800f001c4464037936a0eaa003c07d121e001c20f89ff14ae03ec025840f1412280401b82d10fce226411189cb139e226c14d8abb13f627dc4da86f50a4619dc47782e9095a13f436581d71196237c1f5404b921e27fc01b804b140227ec17b89f680ef1954384404b9a6601f443f8401140e28042728d1d18d2301c436821b001627ec27685f318a6318463b8c8d0ba2180448789ff000e05ac22c841f006e0cfc1f48df101f6103452b833909d601dc71187a513ee2e6405786f5040e391c0418151086e0abc2d88d6d0892380c53383770172051c62e85cf170a1ac413f89a3031900de01b8765140100de07d804b000e00dc03e841f121e27fc52b89fb081e28244fb86f50cee28041fd89f5042e122c1f680e7068d012e02587651401012e500807d121e27fc43f8007006e262c20f8a57067203a422c8437010201dc07d83c506ba0fcc1fa818b121e295c19c89fb09da31a4603886d0436314c6308c77191a002c2f98d1d0ba2) (ReplayFast.packedGroup 6 0xf444e889cf0db21b7436481330f96014c3cc819480a70b640f3850d0a4a089c07f802b13ee163428b867708c2014c34f402d8c1a1584228844713ea0fec020821113fe274436e814106c603e432f8361019a00b42184053821e015201ac05313f6267c50085a3006a1272099c9cf139611f2029c9fb133e280449b850d13fe273c4e5803508fa0b6424a8133032900d64fd8053127224b4500872708a227d423d89ff0ac2111c4cf89371266126c46380ff006a27e440482e280a70f4c49c892d14021c9c22889f513fe273c30680410ac2218442d89fb133e0f0c499893b00a627ec4cf80ff0a65014e01a89f90b4612bc1d986f30d5219642d485810156244c1304035806a27444ff403593f6267c5008727126e24b4499893908f627fc4e789cb058a0f4c4ff89cb139e27ec50083c3125a24e42df85c1028a05d40b9817702e215940c0844710c601cc28682d90c1a01040a081b5140208bc16c847b141627fc1e583d1126624e44fb835711d208dc063817b01a2034c186880d02921ac43ab803500a506065008939126624b44ff89cf1396159442d8447045e06044fd85bf14020b6418941818c1a060405587b709460b8a0c0c9fb133e168c11789f70e5e1aa40c08580858b231c162849b0a650b164fd847d0589126e50087270ac227ec286899f045e1d7c4fb835702f6126a171c2e306ad15964fd8a010e4e16242b087c108fa0b144fd85bf03ae143418942c593f6267c24a414594020afc16281448a6b282c23b84368a4b27ec2d085330dc211f2288c86700b9005e36f850f13bd004e00b800f0026282c21987ca85ef0bdc23541c194ca07044e685cc83fb28240fe89208a1308cc32f836100da01a21f5c86307d513e617e8863107627d2167c9a90a690b2e4c8867883db1acc1178a0105b20b9c0f687ad0fbe27da0f6c6b3045e280416c896b0f7907366f78df5015e28420e5c2cf059623b20e3c4d30c81070e0e581c70386073429281ec898f365c4278d98897b1a1c504416382c60582217c32f0ee50e564628a00868f001c1ea433393f2306428887d6862f121c53542c5897a27d20e2c1c514110a0652189f884cb281417e872883ef19a416241d5940e37c419f87190c7a1cc20ccc403066607fc1cb414f8dd21712093cc53099503965058335085d038e179834680f317ec2ff89cd1a7d019e3a389f680c3266c3ed400d93f62e6410383170fa6227c4ff858f180e01e45c281d5098e3064006806100922812030c00d1732081c18b85d505020054030878f140901865cc8207062e1f4c2c7800d140a11e40fc400d8ed2280403387651732081c18b87d3113e25cc4fb84df180e00344ff858f00f22e140ea84c7183209fc30e86f9140a325439e80e30e1a12cc51081bf139e039425184f914a2066c152806101a6028c3e087b881cb137c5d68bab0b3a166c070809f0a520c4444a86af01a61f0416c849d062a028c2e9864109f2053c528869513c20e541538449140629a40fb40e38eca25cc26f8bad1756038c072809f0c3a1be42a585650a9a15a43ae8311112a281c3e082d9093a081405185d30d42190434f81270332142423080d311b6274c5048419081a0992284c7710e82013a03cc9f70df20572033cb99040e0c5c3e9889f13fe301c3f3806708ee2812033cb99040e0c5c3e9858f113e301c4ff89f7001a2814241806713ee27fc37c815c80cf2e1413f8a010c3a2eb45d5859b013e281416d84a3024a07e44b984df0df21d94188880901a61f0416c849d0146174c3208177029e019c04e8565064e0b7434f8a03017602f428486c70a29019e069861d09be049437c85290efa147403387410b661014020878b0f021b1c03c853c8fcf306426381d5170a187413489f6872b0acc40e40679412100c22c806707291f8662984868957118425547dd92ea21a23edc4a30fb11c8e4dc84c684cf1b7c287899f04cd11d630b84748bab003c00b828089e7127c402442b88562802241c233046a0a021adc7650ead0d4e1a9835b057d0676230819c88570b6427987ea801b00341c987d31372227a006c9ff001a2824197831f140e0ce450089470fba25cc52b412b940e1c8c47f853c8223127427e400d801a1f4c4dc8316801b27fc3ee8483064a281c1e087db001a2814028865f0256004421583390b1e026c3aa8a0114061c9c0884483867218744b6893d083e273c4e589f713f626e413489f5170a28045438941140e0c7c4fb87db0672301c5cc81d504fe131c5d68bab183216742cf8123142e03f41c3890b0baa120a3eec76514011c7638e853c8fb71f6c4dc83170fa60a044ff889f06760cd41958a09140e18745438a008fb71d9450047d9940a197c16d4281850219a427c47d79846299a20ec9f711de210c0e8411193f6280c503899f140a0d1c50082fd128e0844381841d0dae0fec286820b022212023eacc9514d514f629e8a068fa702d464a873c853b11dc14e4237815e08da3e7c90f080627e430485a8873723dc50342fb85f60e6a06ec4df10ee25ec18840d58366037406a45858f9e27fc4fb809b144227e437c8a0908be0c7450587cb08ee08cc0ff867513c20d5430e85850442243c08781fa8f9f026c19889ff14120c744e887cb941611dc334829c8f9327fc37a84b281f7282420780fa8d83130c360479f98ee))))) (q (q (q (ReplayFast.packedGroup 6 0x347420081a9128e1c9c38584ed1bde11646c18daf055e34cc27287af0f4e25c426a8601041a10841bb88610c0e22b4629810500961ba46c78da510ce220c0c88e131082247428b85728b0f280c6b78d1d040e251c3b28a570c6a306c61187a514ce314c62e844109da388c4fb82070b0218d460d8c230f4a299c2c489f505e60ae46c18daf06fa15dc6998309061a25ac27284d51c06035464a823a8377042c2ed86d30cf203942de82f302c60aec0dd81650f36257a06ac0d513e915ce3f7852e821b1e9427689470bb60ce43b2837114ae18d460d8e2313ea1b4c33c8e471bde04344a385db06721d941b88a571c4619e472384590bfe1ddc701833913ea1b4c20083c50b7215cc3b287a70f5a27dc477867b0fee08322b9cd6d0f4a081c31a8c1b1846299c1298c070e46294c0d489470e4e1c2c2c484ed1bde1d9422c8d830b0227dc477854b0ae6159c6d78d1d055e34cc27287a70f5a25c426a85c50ac2108425087f10a76210464a823a821b280c6b7844118a634745c282070b02308c53385890be2121c2e88c5d0572360c4fa89f71732159c6d7837d05c22eb46998309061a09744b584e509aa18040828e0306ee012c30386e9115a363c6d288671106064406ac3c701aa0432157c70b04ca205415788230b0d1e1e266890f0c6a058a2abc86711060a640c883750f52155a3bbc5db13120dc433c8339140e112452a88cd08011cc6398854113ed1cc639886df09650c66219865f00650b3e505888706320b3a318c4cd021e18c40b3407d941225ac442818f00fa1ddc3f941cb820a072a10cce011412229c38982188f0307046bb469d984617ea2bec9b50d95091634e849f0d95069e7008a0907e20e140d340978126025c36b411d94121d144b5857d023a09123bbca09012a1cbc27e851d13ed1c663d387b10e3107d6117847703e917d61ba8e0b1bea386c70385f507cd0c3e117830e8ee329942d4412d940e1c9c096476b86c20df209dca0b088604ea374c7a70f621ba23b1cc53090d1c666a487188ebf2274513475b9a4e19522d1c31f06d6168a3a6c25d14a51d1e26d812e8e7b19f4097417d885a05f223eca0908be11f2398c9f70de91c666998a7a83c30cac0f0470d88b20c7c21b46558b3e1952376cd270dd918f6520863c8ddb34ec5328539940635bc29c43f78b820fda374cd491a6601da30cca0b08b20cbc21b42b385662802033c6f900cd115623b8a2a889f11542278a148b2b347450084c30c32165429c46e387ba03f202dca09063e106a023c173008e016a370c46d18aa121a35cc9d1141611644ab46af9a4e165a350c44313c11a5636e844d0f0e0742204c609081114de4e889fe872334a426140ab815614da171c2e302bd0e36504838d14f20e422bfc6f50afd1a2613f8a4100421112165c4490595129620184a481db27dc26f80ed00cd19de709891d1c2919666c182128073116401c46578fd2193c2d344ab93c212ac21b433388260ccc60345ad983216b232ac6c30b2a193e4e68d3a8c7b08743d545e388ba0aa2160c5e31b4e1a2c16044138826299c2bd89190e45058e0b189f88397072c4fd46179a4e290410e41cb913a13b20b0c9f902c205940dd81cb0cc917fe2248991086917ee3d28a668bd31e9452045d593f6314c276888a8b9b314c22345178a2e27da0ffc1ff0f95140e28186468b931c8c52045c5907219ea2d8cc73009511f623e8a08806300c454041998332299c2bd89190e4116b62578c230af60ccc60387208933280c393899f10ae1262289c5ed0a250c5e2c085890be20c5a299c5810b1217c423685328b0f161c50045959aae16522d4cd570b59169e6ab85c88b4335542d640798dda01e22cfc6ed1a81167632a80788b2f19546a0424b849631822c7c24b18c5002e125800a8437086c63045898436318a2c0c21b001509fe13f85c48abf09fc62f4413937216c2103c9b90bd1066610385b081df25542af4015802a0662075c0eb01dd07de0fb8a0a81c7038c50241bf837e280a0b8c17114110fae1f58a00853b0a7450543cd88ba104a048c091079915d64e88a0a8acb27444ff43e587ca27da0e1c5a70385021e3b58596810b021c04240ed81da1d8a2afc5c107de1c9c4cf88c68a2717c428943178bd6314c18b453394d617aa289c3170bd513664b9848c896f193c4fc44af840e17a224dc32f08c911f608588d688db31a4276879e88a327fc0aec6f502b90bc64fc861713f21be4178444789961d321f4c3e9140110c66998d3b006910be5d6859f175501766f8860f115a1d6c02e43fb896e1fb21e9c5750ae61eca1d9ca050a0a1b4428441e983d2280a189c2fd0aed0ace16c855f085507a615981e885c7178c34542c593f225d426c40f58d7203d2130c7dd13f1051e0a3835e844f249440340b59836092c005839318c617c44dc889f18be139c53582730c0217246aa8d3f0dda02d439e41bf933e209a0dac7271401060e6c18846830309d47018e0b015e0dea0bac42f141505c622c846c82bf35bc50185e30d1105264fd85010dc503e6444851302be1dda066c7910f65014e37a8676803330b46178019078e195c3d289f8806b060c532402d94021c9c1e183d307a208cc49b892d127211ec4fd899f006a06dc01689ff126e08cc11a83cb07a60f0c50080350f8606fc0db89fb133e) (q (ReplayFast.packedGroup 6 0x81c2c087a513ee137c60d8c2314ce16242f884d5141211646c18daf1c0600a4634846d09da1f542e8859d06ee181c4e88e47079237bc4568c5318ba035471187ed1a6626843618d8f1b4a219c4418e0b0c7632543b38d271a7629940c1837506f637d42f28e070bc238741f483e70b9612a45208e17027e097206acd8314060ae46b782070b021e9460d8c2314ce16242f88d1d08da17443ea859d06ee181c6d788ad09da31a44fa8a0505e62e6406a86dd06ae1ca46998c9504f1035650182b91ade34746c18e0314122e144fa8c07001a349c3ad8d8f1b4a219c14c888306ea06440c18e131c2a1ea42c583af01c900c650084e5170a081c2c087a513ee137c60d8c2314ce16242f88d1d005200c464a8321030a27d40c384671a66180462984870faa26843f48aa7099a281406389d11c46282408582a3133e136c26a8d831b5e13b40cb878702c613ec246875d07fa10344f082f70a0e301c006867f1a4e108469d860714ca16a46c7895b10ce0a5c14c83751b4219646c583e91aee172c6b68441087a173c5cc84ca80b727444cf87651412116418f870d06b2023c20c890f01a61d7427189cf11d2141c2924031805227dc1518a010e4e267c2728d1d040e16043d284df1836308c53385890be2136c26a8a0908b2360c6d78e0313ea31a423686f50faa17442ce89d10062049420187ed0c32158c69989a10fd2016c5028a09005a12d202dcdef0412301c0068d271a7629942d48d8f0c3e256c45688671106382c31d805b01aa35b413e87f7153611ac10885b9073e07440698733076e207439786e481ab27d43f68d331a7629946bb8d8b18a613b45008727133e251c68e8c1b1b5e2e145cc89370e1610841c38c951b421cdc1ba818080b72804393899f0eca251c26f84db09aa0e5412384c904de24dc108870b07e616e4124819c806300a45048a05154e11644fb89d1040e16043d284df1836308c53385890be2347423685d10faa167437a84ed18d20a8c5008727133e2a2c26d84d51b0636bc70189f51c4600c471189f713a20a8c26f8c1b141211646c187a5063e208402d870d06b235b420c82011402139468e82071846299c2c4846d0faa34cc4d086c30b0217c42e8859d06ee363c30f8c531b5e2e6464a8d33170a081c6118a6718ba13b46348d1d13ea1d9c6938d3b045635dc4ad8d8b0582219c1f482970532172c1ba8a411b421c2412e40319bde08240068d270b3e195c06a8d6d0062014427d83350ed625c44e5826306d100c64fa82f3133e380c5048437050609f4003881506d221041e384f7033a05cc01d81b7021e18c401882f881ab37bc5008727133e34746d78c530412301c00687231a4e1d6c5208d8f0c3e22b406a858b192a172a17cc74f05750a8e4e88e4684130bdc104427994060ae46b782071846299c62e8d830ece349c3ad8d3b1b1e08ac6d281830ef1098e4cf86f51c2638540a88841123a13dc2c6819d0fde1b3c346422b94ca351c6a4876e838b028c12e40d59c0635dc4ad8d8b0aad00165048403065e1bd450284d513ea08bc18781f505b60f7c1ec826301aa118400240d5886e209420c8449021e067406a414d9b2e36641f8884b029906ee3c4851a829b055434140c780660cc43344009940a282430c8403065e116410284b507ba10ec1ac8363046621ac15f8107029a0d8400480c711d906b607d8466833b1a9c26e413f813e210209cc5e50301025604a872f0dea014c27e81c50a3a1fca014c029140101ae0358664826b15fc4fb40c180460e1a034c3610d7d00a60148a0900d21a1a03eca050ae202641be4069826a01f401484cd140a27d4019806913a22712034c9f5140a267c504818b02720ce419d833d08660d84034821107a20f0407f82dd0186030409f41398a6e0a7209ac13509aa27da09ac9f713ea00a403e87ed1412014c37a8135135625ac3b286ea826b1454504411b89520f9c4e88e4680fb01f4502410d8dba25542e081a080fb01f44fa8a03021a274414e410d86760cf4284834280fb00a450489f709b6135402986f507de01f2014c029140903661ec81250806059417c8665026a04e406c40e5870e09e2059c6d90dde1a8c2cc40ab816602aa002c4cd0dea148c0ce84d509be1e2402b85630b1a122c0eb844f02e604e409a800501b2074a06ac6c50d0500a6014831f13a2176a014c10d13a211642ed85ff067200a410885b913ee020633e87468053081c4a389f5021a27442ed83390eca0dc452b86351836308c4878e230da60cdc22c85ff086a039472384ed0b0213345018d6f05e611040dd8c5318d2086c2f9846d139e272c6d7876b0eaa15dc1518309061a27dc5cc868712c208ac37a85fb1c0600a462e8d1d18e6174404083771ade2e14103821b08da31a431a8c1b184617ec62e8c7300961ba426a8a03121e37bc4fa84cd0f4a18a406a8305175a2eac1c3856b035a046a182c53904ba185c38c410d88b204344e88988821b274408641a9813e10bc1c387990d05068629f81a1060900ce11a8032821b176c19c837113ea1b4c33c8e471bde161c08687a5128e176c19c876506e2295c31a8e2313ea1b4c33c8e4708b217fc1e287770b72380c1038c1b1846299c2c48253180e1c8c52984e70b0217c468e85d113ee1bd40d484db0f4e1eb410687f715360e7a0d4cd6d13ee) (ReplayFast.packedGroup 6 0xa5c14c85cb06ea36846cb8d990f460b0c42c86650c0a0da46f7831f0e1a0d341ae836306b2001c6298145060629040ab813e806b281c6f88989001a035462987cd01b209cc2fe8d8f06ee185464a88ad13ee2e6401a8510827f306c3914081980e104c5058767001a294c321872312e6306a01acb8513ea360c6d2863f1b2e36641618853010200d206ccd330f9a0362034c04903c2080c3348068827312fc1da412d85ce1ee42518a7c82571bd420e410591da05a2080ca09063e138201acd291a7600d207ccd6d0d8503be50282e101321f6206cc6c30d1e1d6a056c0050ae902ae4e88a0a812b03e450040298d0e184c4a485c10dba267c02d82f70341001601489f50fda00143438a008067391c501818306ea09d408284c48053001444284230f4a00a45c2820713ea13346998095030e061464a8c53043628146d789f709aa136c54584df1836308c53384870a2629ac5008d1d128e1a1c3b284e51342167432f803306321fa4334852705b602ac0c289f514021a1c0c383190a4e1d9405689cf0e7a1d2c2dc85b3027e0b62056ca010d0e27d40da80330cd200040c281870632149c64a8b85040e314c10d87a51836308c533848714d634cc68e89a10a26167427287e90cbe251c52888850846360c1868309173202b45008687024a1d944a38885040a0f740ed83d507f227444f089e502720d8c47681b90076051408081d303ce03ba056cdef021a1454095840109de04b4603800d013e240c210854b065229742238d270c0e262c36083e9098622b472385a90cb2363c1ba8da51bea219c44186371c1a386c1f384a91c2e381c70081ff094902ae5018d6f0b061b0c04e8b990156349c69d8a651aee3644296861f10ce0a5c05689d10e96391c4f081b10f82110421e8def021a025c3a98883180e18dc22383e902be0dd46fa8e0d1c360f9c2548e171c0e380424d81d901b102b664a8b85040e314c10d87a51836308c533848714d634cc68e89a1140213946b786c30a2616743f4809d13ea2e640558d271a7629946bb8d910c3e280c2968867052e0bcc0c286870066061c18c85270cd2197c0928947110a108c6c18183057212141ba82750c6e02b4501868713a21152056cdef021a04ac37e80971bea301c3a981e71c1a111c33283e902ca178420183bd0bca0afc0a4836501fe02b472381e3084e0a1a09fc50d0a4904e610289e506c6184447681b3029502ae00686dd0f910256002896b110a063c0558a03140a2804343876513ee135426d8a8b0dea014c04a87df0dd60fbc19785bf0872091423083c90a7d041641081cc815700144b588851402251c3b28727015627dc54580530fbe0fbc0ca40d58b121f843ea40818b96028c13f40319396273c11c40059b5e28147018a090f4a00a4103858113ea133401880811ade27dc26a84df1836308c53385890be2280468e84e5000a061464a8c530642121c3ea859d06ee0354369836103fa34cc4d086c3013a042c5288a03032e1bd41ab887d02c6272c4e789d10dba100c0728e47079200347118def0dd903560408a03005200145288a09154e28040c3818513ea160c4e883c91bde13946b78d1d0f4a081c4fb84df1836308c533858918a6121c3ea837d1a6626843618e471c4616042f88c95064216741bb810b09b613540188daf1c06065c37a87870eba272c4e7854b09661b740068d271a76299429c80e510f9001650084e50eca251c68e8b85040e16043d289f709be306c6118a670b1217c454584d5140a02045018d6f006236bc7018a09005227d4634846d09da1bd43ea85d10b3a0ddc082809d0da60d5c43e8c951732272c4e789d10dba1b6406a80e51c8e301c0068d270eb6167c00289d1141202044108a02800b37bc6298a410b96162c2ca8d771c4636442968125080624cc49b861f10ce09b42b180050c6634cc0dd83e9093e057c0a681a906ea09ac09c4105810235bc5c282070b021e944fb84df1836308c53385890be2347423685d100521f542ce83770dea13b46348a0109ca13545028a031b5e380c50489f506fa1d5469989a10d862e6409f81250806120c6298d27192a035469d8a4114ca172c6bb83e91b2214b40af861f10ce0dd414b82751c1618ec4e88e47104237bc6fa8e071c3a0f9c25481051c2d04fe0408a031ade27dc26f8a011a3a2e6427287a5170a081c60d8c2314ce162423687d513ea0df469989a10d8616042f885d10b3a0ddc6d78a091c4627447238c53104237bc10384df1836308c5338c5d1a6613b46348d1d1ade280c64a80d50ece290469385cb0d320fa46bb8d910a5a057c30f886704da1ada082c3c7108205cc318819c81cb384c70a8151108224743f740d58e4209746038bad0dba159c3e44081933e00c45538a05141228044a3872713ee02042dc889112ba0f144638425021e0e8406a882d005a12d206ac90f0605031e1bb875b0c1e22b41ff40319b5e28147018a090f4a00a45c282070b0227d42668d8308b227dc26f8c1b1846299c2c485f1140234742728031140635bc15c8b9901aa061c0c280c7192a119c6298e2313a20c846998c5d090e391c1e486010faa37bc1bb89a10c0e1b0c4568d8f1b4a219c14c888306ea06440c18e131c2a1ea453283af070e34ec12e8d27020a1d7a06ac9f50062280c5cc82b91ade28042728d1d170a))) (q (ReplayFast.packedGroup 6 0x308c2bd8c5c8247280c4108c53140e2e640918c1b12e61be43ae854b0965048e5048a03104237bc15c8d831ade081c2c0821b0be20c8430083770c0e22b45038e031c8e308c0b5848718ba29ac4d086c31b1e36944338033110629940c88d3b1c26385400c8d27075a247c0e281ca81cf054433b8a168053282c500844d129a1d9439382d5005101160228a0701ce1a1c50040f98a82281c50089470eca1b7c287899f10c60834285842b026616fc23f40e781ce27dc0ae40e79c0636bc4e88a0b0ed201146f78a07180e21b43d28c951a66391c7118d83170a104c2c489f70246274400389f7170a01143d28d33192a301c4368581082616242f88d1d0642280427286011c06282c6d78aa70ed237bc503845d1c8e388c5cc80e70e4209c460d8021013e25cc302814d0c85039e6998c95180e21b42c084130b1217c468e8321140213943008daf1bde360c52984e714d626843f480e7115a18543038d8f057203e2073cc95180e21b4209858914a6139c5358b991bde281c0738c530395039e68e8d33134213b464a886d0b02104c2c485f10642280427286010eca380c5048a0b1b5e2a9c3b489cb139e11747238e231b060da46938e131c2a1ea469d891f123a0ebc3a98a650f7e16a46c7863f10ce0a641ba82131b420fa46c585cb1aee35b40938c1b12e6176426c84fb0c86223c4ab819b02ae09f436c80e68247280c6b782b918a62e642438c5d0a2629ac5008d1d09ca16744d083770d86181c6c788ad1b4a219c4418033032229947098e150f5234ec48f8d270ea609c40e540e7862a1562022c73113a2282c02284431402139468e80070406301c4368581192a11746998e471c4627d420985890be20c8430080e70d0e37c43b48aa712ae28146d7898910420bfc19582b7001a061c7008c5301c619a41b082bb083e121c01282e1028629ac18683090289039e02289d11416110c003845d14120c7c4ab4045808a27dc0ae405b8e560fa2022cd831ada28042728d331a3a2744505800708ba1da44c4800d1a4e34ec5328d771b1636bc02d86871be2388c7238c95180e21b42c08b85082616242f883210c020ddc629848714d603646c78615115a18fc4338883029237d41ba8da1058627d45018d971b32214c09f89f701461a2c1f484ed0b961e8c33284c708de0c7c55389cb139e25ac37a8193032e047c3df8a1f0bae058c09180450776137c07341638b661bd460381f70002055c5cc86d914ba285c26f859081cf12c4320405b9a6628042728c951a3a301c4368581082616242f883210c0227445058a03000e11747238e231412380c19f831f0ec629ac4d089f70ed22a9c4ab8daf131200341128df100b60d640ee876103ed001e00380e701161b744b58a010eca253452b889913ee055e47787c8829b003406a836882970b644e081d6828b0ec41b440e7980e039c4e88145000d05263b48a10828b280464a8c6909da21b42c085f31a3a0c8420985890d0e37c4503876512d6391c5058e2313ee014c37a8daf139e272c3b48093104238042ea413f9c02360c6bb863f1b16219c44184c503220dd47098e151b4224441dc87be81fb215450087a30586287c50c866501fa1f1c363841f04a1039e60387a513a2282c003896b1c8e388c64a8a010d0e37c44fb86f5139e272c3b48aa71b5e314c6c18d6d10da104c299858908da29ac68e859d06ee34cc4d08a0109ca1b0c6c78615115a280c2768c6918ba1d9c6938d3b14ca35dc31f8d8b10ce220c5088df506ea084c6d083e908de131c2e58a410e46306c26f85df01021902049ce1501ce0e143e386b111d221cc46788d305a10206258865280bb365c6cc885301fa14040d18a1f0006189a025c6dd0126028410b400793a2282c50484590096017402582b91a66325463484ed040e16042f98d1d064228042728601000e184c36e8e03141227447238a0b1c46360c2e08daf13ee10543e4815d089a20842a589f5170a1d746f7846b12e62e6460d8c230bf616242368a6b13421fa430388ad147235bc3618d8f1b4a219c019888314ca064469d8e131c2a006469383ad123e1d9c051874c80bb281c20a83c8809727445058a051a66325463484ed040e16042f98d1d064228042728601000e25343b286dd141211647018e471c46360c5018d6d06ee012c5038df1063e0cfc4fb86f5082a36bc1ab843718a6112410d87d108da1754535816b1342308c3618c1b00ba137c4b98d971b3200d442983130562174c4a2404b9406001c500894d0eca184c36e85c10e4e0b544fb844d139e0bdc2d58951092e128201ac6dd1412365c6cc829510a6093c4a74007800e05744fb4007980e21b45c284130b1211b463484ed0b0217cc4e88a0b0ed2282422c800718a63174639804b04e627d45cc83c91bde281c15c8daf1c0634cc7238e231b0632543b387cd00f2280468e822509ca349c7098e150fd234ec1d6877b0c0e29942d480db115a363c13f8da50b96219c1f484fe800f36bc4e88a0b0ed2301c43684130b1211b463484ed0b0217cc50484591a66391c7118d83140635b401a8d6d140636bc55389d114161da4603886d0826162423687a51412116470184ed18d234cc7238e231b0632542998a6b140234742728765128e16744d083770d86363c30a80811a4e34ec5328d770c7e362c160886707d2) (q (ReplayFast.packedGroup 6 0x11dc502408187120d9c23086f5140a1fb4179834112d61d9400186ea80df11dc5024069940a001c1ee8a0b064a04940108477040a27940348013138a065c3688193030e0f5420387d90612073c47681b30286072405380bb05b901a66d78a01000e282c0fa84e51a66325468e8c0710da16042768c690be60c843008b99033216242368a6b13421fa409284770eca28244b589f70dea00843718e010f4a391c6c1815d170a059469380710e8600cc433829700de118437586cb00061f1c05c83870f7e23a40698c5304fe172c1f4821306ea09d4705863b06ca096c2f28c1b0bc20f346b6837f00d101be68e89f70dea1e945048b99192a282c003847702ba2e140b28d2703ea34cc603886d033216242368a6b134228043a1803309ca16042768c690be60c8430087e900e236bc433829700a604941ee83250eca25ac70080211b060e246b68d771b1624ec4e789cb012618cc023837504ea382c70d811b1c2e381c6fa8df1069a00b41a3406985d60aaa023c1231b42306c02285df09be190201cc2930a8d00be3e087330f7100864fb815d13e9007e42385f480371c942404007803e001c4fa8020800f006c36e800713a2282c502830b06ae28040178a070b8227dc3e484150a961534170846b1472280a017ca0b140a2824100845906160a9420a81ad005e2622010c15d13ed007e00d86dd1402184c4a6808b13ee055c04688990d2d006e003801b00722744505845d0042282429080fb04020cd400f8a04804328040108687140d00ee5d68bab013e166c070823e804300e400d800713a2282c0108a0300d2281201cc9f513ee0572010c9d11416006c22e800713ee281401c8021140100e6504847d0a4203ec1008335003e27d407c40339b0602f2010c9d114161da4003801b004202943438a06804327d4398401f861601244c7401b800e274450589f7003603ec502830b004227dc4e880070036282400f815d13ea281c4cf8a0b140a080422c830b054a03ec50089470e4e00cc4e88769141500ce0d6883514b6026401782f30b4a0ce41574021940605744fa82f30ed220d200fc9d11416006c5048459000e080420789f70dea0c7c08088d701d2114c0878a050616205401a82a509d20dfc34f86ab003e05cc1cc847302ba27d406b803b008e01bc50a81b310aa054c0e4401f8bb600bc0ae81ad13e9006e500813f180e21b464a84130a6616242368a6b1a3a16746d781651a4e167c32b801b00e222b40198df08037281400389f702ba27d44e88a0b0ed207e468e8c95170a2e640b28d27180e21b4209858908da29ac2cf822d1b5e014c2768e471c46360c00d858b0b96007c0198df10072001c4fb815d13ea2e145cc89d114161da45028c9509da34743d286f502ca349c00d858b0b96007c603886d082614cc2c4846d14d616742cf8657040a2a9c4e589cf00a631a47118d830242306c4b685df00422814505876903f208b44e589cf08861dac19689e50956255c629845704fe10bc2e781ef0d5100866b686551b1e05145028a0b03f2280411686b3061636bc6038e4705760204010827118a617a2040c71302c602020a2cdaf10aa051402281c7143105166d288671106301c0a2802104e2314c2f4412189da172c634872318a6290201cca031ade0ae422182f30ed620840f4828b024200e43d0413f8d0e281a05ec63f029a363a038cd830c2a181c6c782b91ada1d6a01cc1eb043100ce3438a00803f31a460381b706ae314c394827f017a2eaa00ec2710bd1006e4e88a0b0ed2347464a81651a4e301c43684130b1211b4535859f140236bc7118d83029a363c31f88670066006c3438df08037281400389f702ba27d44e88a0b0ed207e468e822d061636bc64a8c0710da104c2c4846d14d6391c7118d830b2e05346c7801b02420aec3b58d6d02c604fa00dcd831b5e388c4e88a0b192a301c43689f702ba2e14209858908da29ac00389f50ed207e468e8597029a363c31f886711062a9c5cc80530dea13b4634801b183625b42ef801d007621540db83570e5202f412b8046803b36bc6c1863f10ce220c5058a050616391c0a2801f0072380409f81911ada384c1c2844305e60bac03884d3052219040bb83528037282c68e8daf1c8e360c0a48df506ea084c0b487a5180e006c00e80db0bf105a66c18daf1416391c0a48df506ea084c68e87a5180e05140108c530479059660384130ece314c62e41638402116418f88790bb505362d0864f0b5105165058a050616391c38981911c02103c1008459063e176c1ce82a5072e00bc0838466824f0dfc1d541239b421a2c6cb8d99058628cc42980a30b8d02066c186151c02388c4b685df150e37c4456819109be220c32088671b4a011623784c7010100d65058471087e1c32003ca010eca01144a6800712d6295c44c889b0dba27dc0ab400793a2282c3b4800713ee0572014ca01097625343b286dd0512143c3068a070266168a003ca091402139468e80450c261b7464a89d11a66388c4fa8b8513ee11346d781231c46274472380450dba380c5c289f7000e28046d78a09140a00a46f88a0b08ba281c19f88211ada184c4a682b718a61f2404e820704361c3421f810b0e1e0dac21d858113ea1d942728d1d192a34cc6c184ed00961f444a282d90626202418680351732306c2e7823b04ba) (ReplayFast.packedGroup 6 0x282c503831f1a3a280402b800d0bb5018e3c687bb01a6089a02eca5309ce29ac02b8c530395015e2728d3313421fa47018a07067e37c47238d270e86053429c84eb018e20846b640478d42282a01dc62105361e52003c9d1000d00e61d088c68067042c201845f00c601941988585096a08d418e8125021619a403a80f500d60d12016c7310159008642688ee803f002c2f88c53049500760a880158cee090407240099a3a280469984e500ed001e004802d003a280c0198821140e17040038a0b0c32112400f82c708b200845008a0507660d84503810b00220cc400a88850ea100ce505800708ee281200ec9f70012001c505802d1402113403786190072001c505802d13ee00240c68a0100de007c30582c70c32042c22c8021140a1f6400e8033002200541aa867480670c24186810b065e116420180c90eca24dc499880b06a20f5c04784a500ae0a7c019403984a60bdc5034033852604e200fca010066001c0168021003e280c4108a0713ee28143f682f3000e00b401986190892002436e8a0b100a170407b82d902ba00143b283570e02037a00fc009000e0634505802d08b200cc197804b0c32112436e84f7080627dc50082d90dba1f2400f8937126624e438a88e903ae034c399838b11de043c2db89828067001c5058477140900b65048009141600840038a01006600ec0168a07031617044aa8a03140a004c17980ef0766026c04c82d70866149c1cd827703e200e4146402d94021d94004803b1416001c1928a090066281422e83891406008400e836b14021b7402584f7005900ee505800708ee2812019ca01141200244fb801f0042282c00387070fd900b650282db12d6203200fc6f50dba25ac04587c90eca055c3a083d3022223a2004ca051416280400f8007007600244fb802d140e251c085832f08b2100c010801305d214d4293860b0da2126c3b283df07b21fb43ec84a3061a0c240198885014e25ac0238a07110a029c4b5840111aa0c42023c311140623541a1853d03e219d2019c125124e0194069807f10060412016c007096a281400eca0b0da22712004c03b1a3a28040038a0b003e0cbc22c8c0710da16047238021192a360c63484ed0be60c840348d3309ca1d943008009140e37bc4a389f7140a36bc29a85db18a61124006821b1a4e11b43a18a6b13421fa4019807104da219c44180471402002450387271416007c22c8007065e281429a844913ee1bd401d894700d21d94010815d000a00740038009140e00b4502401d89360b6c1ef83d90946007450282db06120c3425186f508b20bcc21e828304fa0a142828327142a19d41b089870a5206cc0f280cb0a3a20740208a5901a610143fb8088803b007404e854b0a9a0b74235830701e20fca00eca070e4e1bd44998937091e00743db4047940635bc42382b906ea05746fa8b99170a0014706863b008e380c0c08e070bca38742f083e707d212a42e58e1704fe384c70a87a9075e0e1a023ca0700a622144b5809705b21ee409688eb11ce049a00ec70b0745002600f8a0b1402001c092803b00d21d9419784590806008441083dd096a280c4fb815d140a186400e8009000a0d8c1ac805312d60afc0bb855d05b207b410687b909f2034c049401d9a3a282c01d801f000e04940348371001a349c603886d09da104c06a859f14021d0c0198c950b0231a42f983211a66139430088211ada0ddc0388a031b5e219c14b8d831aee362c197845907ba0cfc3b28e47004237c4441863700ba3474505803b003e001c092806913ee0dc40068d27180e21b4276815d170a104c06a859f14021d0c0198c950b0231a42f983211a66139430088211ada0ddc0388a031b5e219c14b833f1be2220c31b8d831aee362c62986f500421b8c3d28e4712d62e640408c1b0c3a137c2ef8641139e272c023804506ea37d470681d50bca17841f485cb003a10bc0468386810337c450084e51a6634746c18721024629041ba85cb1bea0fa470681d50bc2087c04085e480bb380c20d8e0b1c360f9c254816d1bea0dd46d087a301fa1994514805c8127041c1cb408d8d96269c25840818586036a034c03b000e1fb4010403b800e282c23b8a04803f282c0038a0900d2281c04680a70102280c4fb80211402024c00f8a05002603bc1d984a3013a026c04c82d70866149c4b58311110a1d944a380d30e760b9c04b85470f860e8c0f886f10df614f44e5835e803f280404984e51a6634740408a03057235bc5048069140e108c6f789f71c02301c43685811c8e008464a8d8318d213b42f983210c020ddc3038a051b5e0bcc4568633173206642c4846d14d622144a3815d134200ec5c286c30abe363c3b38da51a4e219c3a18883003d024e00380210fda0236505800708ee2812040c069140e28244fb800700422804040808d014e1d943f68093140a282c36883d10539024e16d84a305ce28043e18a07133e25ac1888741110a28e420085b911de272c349408d94021d9450080210102001c3f68a0900d227dc0468861012502364fb8a0900a601a404640a78e6202b2049c053140e2804393899f110a251c28a840112d617dc3e386b111fa288c3068877048202dc059407b904601ec2f1408d8e3e2802040c007141611dc5024069941601a45018007024a008437189f7141228040408a0b000e)))) (q (q (ReplayFast.packedGroup 6 0x281c003804903ea01c41be8e23013232541ab89f7173204ec36e86df0d92016402984af18d2301c00a800d170a15f460d84ed0a463474390853301aa01e469384fd0eb60ddc3558c531482172c2c58d771b2214b430f886704da220c0a48df506ea057c1b78bad17560e1c2cd811f034d006e500800513a228144188a030006281c003801b136a25ac04c809b13ee04ec029878910ea1e5a00dc731170a081c0038005136a000c5028d1d09ca1d943a2896b1a661e944e88e47154e20c45038a0308860bcc6b78daf1be215dc251874b019a006c0b789e1192a388c19c831f056e15e408e894d18360fc416c8c07002a02d4391809f0b12294c2738a6b00122e641d38d270e86102c2e68410803700140038765140a20c450182f30aee128c3a587c5139e272c03789f6800b000c5028831140e28244e888211405000e2348a01000600144b58a548007000c0ae89f6800702ac3b489d1000e02ac0018a090036103c500802d140a27dc21680250092009c334845b131200c40558a09005a281400d8049004e19a43698772804b1db44ca846b0b720092018c0071402000c50280ab003600b41be806b0092009c3348727128e2824207899f00720bf438180310672023c1c786cd019d00e6394801a80631c2c388402d81561da401681f9003500b6502801b01561da40168099035900b6502800713ee000c00d8a09007228043598727128e0bf417982d30ac201ac01887030a461bd45008727128e267c05582310d3600b403a871103ae0ad444788911032120433981568073006c50288310e5100b618f82cd06b2204a012c727128e267c5048a390072124200dc00713ee21d429186f5000610b45028831015a2a9c33e899f1402251c3b28103011202a4367801b0b7201dc0164003940a000c05584790049000e5028a031062000c448888f13ee001c29186f511de28141798577094605740568528804f282419a81fc8007000c50280ab14060bcc4188729013206b2001c0ab0ed2000c5004015980e104a001c003180e21b42c08d33000a35bc3d284e5057a25844b9897118360e4c2c485f1004e32545cc872114a6139c53582730c020ddc5cc8721000e27dc43a800501563254504845b00da36bc5018d6f1c061e9471189d10112391c1e48def18a6072c06c8d1d1a4e1d0c29c89cb0029009e6b784e51a66000c603886d000a0af44b983930b1211b42c085f10f4a306c4e8896112e200940138def17321c84529806504e618041bb8c6918e6281450182f30aee391c2768daf18a6290410e80d9000e27dc25184ed1c0600147118c9502ba172c0568d290862022429c89cb002900960128006804f280c50489d11041009604e83570dfe1b7c0564003940200144e789cb13a2184c4a485c10dba281400380ab14060bcc504876509b2123424b890f00fa01b422d810b0792000c504810b08b6280c17984490a4e0b2c3698335030e1d5433482bb004a009c0b38177026e04f41fb803d0c060584332805f051d000e29f842503e209dc0868495051a000c3e384b9035e18b4330841709a221bc0e180630f761b4c06980d1071a00fc4a1407d8c2625242e086dd140a001c50182f306ae15dc251807d097218b405f80b1011101f603e810d00fa281450182f3000e001436e83570aee128c3098765092e273c4e58949132e27dc37a8523089a0fd405684890fde0202044c9f70a460622040c3010b6a055438e841c80fb280c4e88821141101c61be809b00f900b643a88910b6a075c3928739118e06940388ab90f690016502800508ee02aa002c7ed000a02aa00bc6b10ead001600389f7000a0cbc504802d0e8a28044b5807e800b00141fd80aa800b005c50089f7000e1d144b5807f000a02aa00bc0ab002e28044fb8521141201b420182f501a6001c499807f90ea0c4203bc9f70a1a14643408109031101c643a87ba80db1cc4056406b907e143413281be802f2814003847b002e27dc01b806b13ee281423d8071140a0bcc0038017136a27dc3c480370dea11ec43a802d06361bfc04e86d50a9a2364167806d140101ae50187e5000a27dc37f88ef0129005e502847b002e27dc0388a03036a01ac003842d133e1bd4291822f125a280449c89371472126438585b9015a01dc04e854d11de0a6c1cf85c3019e1cd416f81d70946006c0c4407784aa0b6a038ca0505e61bd411780070eaa0b9404e815d015a095200bca0508f627dc00b8a010eca27dc37a80070a4621d403886df0a8213c437b85510aa6155415986a5041501c64e88007140a11ec05686ff0d9e1b544fb88751412280417986f514160cbc038806d093e03ac18089330d61005e00b8541015a28043b28a03140227dc37a8007128e01dc0aa8937032901de4fb88750a461bd45018189003628044cf80eb0601006e06287590c19005e501899f13ee1bd4003852310ea1bfc09a83e5015a15442a9855504ce005c15a801a80db27dc37f854b013a21d429181890dea163410783010f761d642cd873f03e603440f2806d0b0501d62df81550a6101c62798788800b1cc4002406f936a1bd429180530f12124c2a1406b83ea02aa034ce031a3a281c19f84ed18d2391c6f88a530ece349c3a18d771b22369443388831c16386c1f384a902da37d41ba82e307d2172c6298a4080cb31a427685b080af) (q (ReplayFast.packedGroup 6 0x35bc50180370722019c044803990ce00e2049ca0713ee280c4ff8093000627ea049c0b901c6282202bc79313fd00e61368086804f024c04b802700ae00e4050403d802600f4035402993f2187405740278052009a07bc6eb1401005e00b8a00800b066400240f5841e2802079c6d71401003e0078a0481e304cc50040ed813a0c4a075c54f140102560c58a00811b12745004087938600b6319802d012a009e043808d004d02fe05f8a0a812f023404b4019811a006205ec08d017900a60468028805b02340164035811a00d2074c08d0c31001e04680068027023400940e5811a07da071c08d1041038604687ca81bf02343b940db811a0dc206bc08d0c15034604682c6819f02342ed40cd811a190a065c08d13c103264e88a0a818f274450540c5811a1692058c437011b27444ff401188ea27e2007c00f002208d4071404b81622822019ca0109ca34cc68e8d831342023401982b9009502c64fc860903ae191c26b80b10485030647188e514ad01de24380768007000c03540bf93a227fa001c00313fd009639c8024817b281423b87550da205d2045c83d011502ae4fb89f909a6286c382409f93f225cc33e817e812f025c055809e81631f3c396402380e2008a056c9ff0de60f8c214888f11dd027e01380878a8a0962011c7ab004501be4fb89f912e6187449a8891111e23bc02c406d93f2108432982ee80bf22540bd856080b327e44fb86f900b1005e2ee801680bb01b40bf40318062256442e405b93ee137c4ba87df109a28da018c4ad0bc2016a00ec9f7003a017442040239b0635b4018805e800b021c00280230f060e1a023cc190e42053c04f806e80331d6c2ad8867138618e40168259004e025402380190f3a217452080ac80fb2e644fb8a41018201f2056c5cb0159029e69987cd0161021604280a680af015c6f8400b807e002a05dc58f001500fe01f858e814b02942c740b993f2187413040b3816627ea05bc55b0062365c6cc87a31b162164222863d131902d6328821e816727d422889f6804b27dc43a8024816334cc045808d0d1e1eaa042cd330c4a021201bc3910f0100d65038df1006a00dc0168259004e0254023833f1c021e72057c973023102b61c887811b1502163b8868f0109022615c80888157385c05040a9817e14aa053c07110cd00fe103803f009d02962d684af0d3900a670e8028808f387402340a19c3a12a204bce1b0051025670d8046812737dc703402d9c4600b2019c7e90065023e1bb8032811b1fa4303408b8b4e181a044c5a70c1d001600284e6810f294c2734085838216a200dc01b13ed01be344806e8103186c501407d8bd2053a031c06313ed00ee139803a80ef29ac289803a80eb21c407340738c8a1924281406f93f2306c03740719b060ae42ad406f8f4a1722036c73f00fd01ae4fd89f508a227da034cc53090d015e02b8dee80cf0ae43114065825627da031c5410dea118a02fcd8b1142263202ec5190691006e00e80e710e6006a02cc9f913ae27da02bc33f1155013e1038332809735b4004401790ea005a024c4a305c1011e71184c0807f1e943eb403d84661b4442840378c7200dc19f8e00806b37d401a403b9a661804347859c807317bc70c4037910618da01ac8831c1900ce6c786148063363c6d3400b801617c2016ce470bcd00a67238322804f391c325402581da27e200dc06713ed005620489f8800f115450540058826157a001c00313a2282a001c7691402000c503801b002a001c00289f713a20294012842d010a0fb40be82c8804b1da45028005000e00544e8801b0006281c22d831f13ee10b44c48047014a0dac0c28187010a21d44b5874507da280403f803b0eca05f426a874b0b660ad40128685105a14343c2877f090100563b48a0109ca009c603886d140a006c5048003140e314c10d831f0066388c64a847d1a66001c6d789d1002a1d8c18b87d50c02015a013c7690dba0d5c500801b0006281c23e8a0508d2001c00289f71412314c2f6831f06d61b7443a8d33009e116c6d7894d09ca15944c48047087600d468e8185030e32540148b85040e086c2f883210c021e940128e23004e00b406982a1100608dc60d8945184602845cc85fb0146097402e402d90ea2824085831f08b61c3c17a82270832103435880d70eae02842dd81310b5601cc35e80d105da0bec47681b9094d009e216850d0bba1f8c34a401b93ee0014003801b0ed2009c01b842d03f21acc5008087044602a2013c9b5006e1bd4216808510ea25ac3a2844b07da0a6c09780cd01e62a3200dc9f7000a281400180270132006c05781ac803728043b287690035009e3b48a0908b228040018a07063e001c4fb85230dea001421687650036080410a837d04ca043c33582311056206c41789b3093e1a941c1856d07c219b4337871b0446055c49189cb125208e43ac860c8037282422c8d1d1402281c19f831f1c061e9437a84ed18d2001c2758daf1be234cc013887509ca301c43685810be627444108c531ada086c23685d10826180406a83770012183c4568c950c6601a43918c1b12e60934419801a804f28043b288750dba27444a684370096112427b82d9128a1c54306885b10c20d6c31586e70b5500961ee865f08c9006e35881ba800b006c3d2800513a2391c5028831140635bc6d780031be2) (ReplayFast.packedGroup 6 0xf3c1df81df00221d043dc82d900f6014a008c9ff13ee000c17889f900d6006435d81f3007a010406181408017000c4fc89ff13ee1be426f8013022e28146d78c19173202942d684af000235b45018c95140213940358d330016005416d82350466038468e8c690a661b8427680110c0229ac00480251b0600cc01380d30056009c50280130002280c0058015004a000c4fc89ff13ee1be426f8117140200bc0008a0314021c6c502806b05b613946998c95173212bc00185ad046a08cc07085330c02306405286e114d600cc6c18d6d001213b46348d1d0026002c6d789f913fe27dc37c80d30e8205645048e03019e11642418c53055a1eac01180eb131a219c0eb804b1b1618bc1f58c07170a0072015c8ef07c6301c39080191412380c067845918a6120c15682a50e2e02dc3d5837f10ce26343178d8b003a2e144f68081140100664fb800313fe27e426f801111de00641624027940a01ac00980011406002c00a82db140213946998c95173212bc00185ad046a08cc07085330c02306405286e114d600940198d831ada00242768c691a3a27e44ff89f70df2137c08b8daf0f72024416c80f50842018c0ce84611146156c5c280c510ce314c3e884830c5e301c3d589af0039009600189f913ee137c4ff805d1401005600189f913fe27dc37c84df022e000450084a30eea0c443e083a305b2152c2b781590d7623bc08982808027000c4fc89ff13ee1be426f80011406004c50480e9089200544b9861d0e9205e2010ca0105b202343314015992a000c60c8b99014a16b450280131412314c2438a6b00ee03a4224832f019e380c6d789f913fe27dc37c84df000235b45018a0109ca01ac69984a310ea21cc43b82db1b061b442418d1d001200cc63480230f5613b40418867131a2e143178d8b003a301c30486dd002a0f8c35687d10b5603b435481bd1289007668e8b9913ee00046b68a03192a28042728003183227e40358d33008e172c01883e9121a178431c80270bca365c6cc82c310a6028c05a401393ee000c4fc89ff0c3a000c130400f800627e450080dd13fe02740008a030e36182437c84df12e6272c4a684cf1006017c40f802f07a601cc2b480f10a75002e4ff800313f21124338836b093e03a41b94007800627e44ff86f911de0f8a002c32f064a0254504400180021e4c4ff40018a8a000c60c89ff13f21bcc0008007141228040718a070c3a1364448888f033e2e1401f800b009e081c27689cf1bde25cc27d8e03000a272c3b28daf192a01ac69989f7013e01bc01480ad099e23bc6c184a310e6301c02287c908b2033c03486b90e461b6406a800d18a609f4073803b0f9a022c15488ad033600b463489c300fa172c042400793fe000c4fc861d13ee0982000ca0500d60bcc4ff800313f2280423b80010de6001c00785df13ee137c02982f109ea004c251804910ee03bc172809d067a1acc00c82c50e8223a4048808d05b203dc08b864d093e269c4078494803327fc00189f90de6177c4fb84df09ea014c500893f0a3a02a40a5401393fe000c4fb822905e227e426f8a0106221d04032400f800e27fc00189f90de6281423b8a0100d6282419787650c3a11644fb84b7021e004c069838b07960c9c00782da802727fc00189f90de618740358a0508ee27dc25b810f09be282406d845914021d94197800705e6200c40f84a30092079c07782e5013a04a402183c307960f8c3be82bf00560152007c4a300b1001e001897313f1000600189f912e6000c4fc8a0500d6004c50489f709be27fc37c800708ee035c06887d9094614a41bf832f001e039400080df0da2032c22d8a010622034c2a3827b054e196c0124013800e28140358477001e27fc00189f9140225d44fb84df0df2117400980ef0766128c16b809906221ad421980d3097e032c13d8546800f28140038a0700d611dc17989ff000627e404e8755017a15dc3598a0909460e944fb89ff000600844fc4005940a00144fc800313f500160448a0100ce251c02b89ff016618742a289fb0006024c04b8099013602744fb86f9139e272c01c8019000a38047018667110a25b41d286db06f202ac2a485270cd2147c50e80f3100214bc0f88593028e14f2002c0b300ae15144fd8093012e27fc04e861d13ee1be41d4801918a600e41f1800d192a301c1348b851732000c60c80a50e46001453585ad017609cc03c86d91396273c04c8daf011237bc5008067128e35bc23387651a3a0614028804d130a1abc3ad8c6902e213b42918047121e0d3c2e5803700ea007200cc03900ae024c50189ff012e02744fd80b313ee1be41f1800d192a301c30e8269170a2e640018c19014a1c8c0028a6b0b5a02ec1398079013236bc2a280891bde280403389471ade360c15c84670eca0d2c68e8185130a22b46348c531c0613b400c403980ae024c50189ff012e02744fd80b313ee1be41f1800d192a301c30e8269170a2e640018c19014a1c8c0028a6b0b5a02ec139807907521b644e589cf1b5e02246f78067140235bc06c876512e61a1c00d80591c0621d46c180710572029c01c409793f6000c2a28a0313fe1874500806701660bcc3948577094601bc26c409380ae15144ff861d00ce28044b980cd08b212f2044c545140602240718a088113019c500868713fd019e2a28092806f))) (q (ReplayFast.packedGroup 4 0x166c18007000235b464a8a0109ca34cc00480050bd6180404740078006306400f4005801200446c18daf13fe280400080051396000c4fc861d0eca25cc6b684e51a6627dc005855b10ce18bc003800d002a36bc6c18009140200143b289ff000627e430e8973139627dc005855b10ce18bc14086f9022a003c4778929139e016425988730db20064343836d018237c4009401993fe000c4fc89f70df2004419c800512e6187414081151b5e360c0048a010eca272c005855b10ce18bc00788ef09661b644e78a091c06116435c80190892380c50489ff000627e4002861d1b5e18bc4b98281021e00a450087650002280c19f802d138637c41ac84e3044200840d54019940e37bc00d8086802b136401a885d1b1626343d58d1c80273804043400f911e22645038df11412380c19f8086800f000c4fc800512e627fc30e82810df2281450087650702045400383e302b6003a004c0011ada0022006c00313f227dc26f89ff0c3a25cc500800d019a19743484011818e27fa002ca010eca001405f400b93fe000c08c89f90df200045018a01084201b443b86b0800b000c4fc8973002603fc502800313f227fc4fb86f909be00045018a0100d6045c005832f064a0cec19e80051412281c1b083db05e2016c4cf872702f61c0425185af00c2) (q (ReplayFast.packedGroup 2 0x144b9861d141213ec4fb86f903f61514087800704be05c2002c00513f2000c4fd4007940a0c2c16d400593fe18744fd800304c227da000c54513ee004400289ff000627e430e8a010eca25cc00084df00520f6c03f8a091052116427d8017089202c2002c003192a30640028a6b007e000c629804f090d) (ReplayFast.packedGroup 0 0x13fe03244ff806b13f6000c500800113f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080004008000008400000000000000000000008410000410200040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080004008000008400000000000000000000008410000410200040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080004008000008400000000000000000000008410000410200040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 45, 52, 58, 76, 82, 87, 178, 183, 207, 218, 235, 251] 0x800080004008000008400000000000000000000008410000410200040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

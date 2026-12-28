import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ea354698c5)) (.fork (leaf 0xd619431823) (leaf 0x133836))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd9dac248)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1b43584d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xba56d236)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023fc70881)) (.fork (leaf 0x19a2444688b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12c828)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x115623444))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1288a0)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ee3bc73867)) (.fork (leaf 0xee1d439853) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xae12423843) (leaf 0xca58d240)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x19222424809)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1005f93f0)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be3646b857)) (.fork (leaf 0xd219422825) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x2023e440879)) (.fork (leaf 0x14227c4e899) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ee1dc33837) (leaf 0x144e82286))) (.fork (.fork (leaf 0xde14427847) (leaf 0xdfdb836e)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d639c718c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc357f23c)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x72064)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xfb5ef25c)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21a432829) (leaf 0x138840))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb255d2b8)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14624c41803) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xeb5cf252)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d239c64869)) (.fork (leaf 0x1e61ec39863) (leaf 0x140850))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd259d338)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf616c1d81b)) (.fork (leaf 0x1722844c889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x105e04406)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe61ac31843) (leaf 0x10de14426))) (.fork (.fork (leaf 0x720dc13817) (leaf 0xee1cc2b853)) (.fork (leaf 0x1be27c4b81f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1161ed)) (.fork (leaf 0xfe1dc39837) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdcdb2362)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1101df)) (.fork (leaf 0xfa1b42682d) (leaf 0x128649276))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbf57723a)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x4e01c)) (.fork (leaf 0x19a2744680d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12d8aa)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be36c6985b)) (.fork (leaf 0xf21a433865) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3cc6a8d3)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe7dc8250)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61dc39863) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xce595242)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x13a2540e815)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1035ff260)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3545a895)) (.fork (leaf 0x14227c48821) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x144858))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe2dbe24e)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d239c718a7)) (.fork (leaf 0x108a0f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc6d8623e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14224446889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12f8ae)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1398c2))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb6565234)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1922a444809) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xeedd63aa)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1d632c5586b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd5da4346)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x620bc1682b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10960b264)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 1 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 17 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xd619c31843) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xde19c27847)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0xf21dc33857) (leaf 0x142854))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdbdb035e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1be36c4f85f)) (.fork (leaf 0xfa1b43284d) (leaf 0x126645274))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbd5732e4)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x5)) (.fork (leaf 0x15a2744888d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xf4de2258)) (leaf 0x1151c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b23544c859)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1ee39c6b8c7)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe6dc6250)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1e61ec3a873) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x121812)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xda1341680d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1025fd260)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 19 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ba3344e88d)) (.fork (leaf 0x14227c4e821) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1021e43a859) (leaf 0x145e84286))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe0dba372)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e639c718a3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc4d82302)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x610a212422843084)) (.fork (leaf 0x11318f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xfc5f13e0)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d21e434865) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb4561234)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15224444809) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xed5d3254)) (leaf 0x1161bf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1e61cc31853) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd45a1246)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x15a29416825)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10760740c)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 13 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 17 4 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1b434865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xea1cc32863)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x114a27)) (.fork (leaf 0xfe1dc33857) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdedb624c)) (leaf 0x3703e0600b916c2a04c038)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023846f8d9)) (.fork (leaf 0xe21bc2782f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc157b2f4)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x5b036)) (.fork (leaf 0x11218d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xf8dea25a)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xe21a433849) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3cc738e3)) (leaf 0x1111a5))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x20220438861) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe95cb252)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e23a473869)) (.fork (leaf 0xee1cc31833) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x122894)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xee15c1b817)) (.fork (leaf 0x114197) (leaf 0x150870))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x131832)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(bitC h 17 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ce1dc37867) (leaf 0x114621440))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x17a2ec568ab)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe3dc037e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1021c437869) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xc8589310)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x18620c21803)) (.fork (leaf 0x1aa2744a893) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xff5f725e)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ba3544e85d)) (.fork (leaf 0xe21b43584d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xb8569236)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19623c45883) (leaf 0x149862))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf0dda256)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd7da8248)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1be2844f897) (leaf 0x1538f6))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10a60d264)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xe619431823) (leaf 0x10c611266))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0xda19426845)) (.fork (leaf 0x1be2844f81f) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xf21dc39857) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdb5af24a)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21b43284d) (leaf 0x125643484))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xbc5712e0)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023e470881)) (.fork (leaf 0x19a2744688b) (leaf 0x14a864))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf3de0258)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23646a899)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1368bc))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ee3cc5b8b3)) (leaf 0x10e1a1))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xf61cc3585b) (leaf 0x14585a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe65c5250)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1de39c63867)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13466127c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xcb58f240)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14e86c))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1308b0)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 19 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(bitC h 15 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be35c63897)) (.fork (leaf 0xea1b432825) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822844f89d) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1021e43b869) (leaf 0x145683286))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe05b9370)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d639c71863)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc3d802fe)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x79072)) (.fork (leaf 0x10d18f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xfbdf025c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf21a432849) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb355f2bc)) (leaf 0x1101a7))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x112a23)) (.fork (leaf 0x18628c41803) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12a8a4)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1e61ec39853) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb214424809) (leaf 0x123816)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x14227c1081f)) (.fork (leaf 0x1b22e44c889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x106e06262)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 21 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 17 1 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1a432863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x20238440861)) (.fork (leaf 0x17e27c4781f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0xee1cc33837) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12681c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x116a2b)) (.fork (leaf 0xe21bc3384f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc05792f0)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x5702e)) (.fork (leaf 0x10e18d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xf7de825a)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xd219c32829) (leaf 0x1378be))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee3cc6b8d3)) (leaf 0x348390560a814a28842024))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021fc3783f) (leaf 0x14685c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x129822)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf61dc39833) (leaf 0x13766727e))) (.fork (.fork (leaf 0x109147) (leaf 0xcf597242)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xbe15c0f817)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x103e00260)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x17a2d4568a5)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfa1ec3985b) (leaf 0x148689288))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe35bf24e)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de3a473867)) (.fork (leaf 0x10c16f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc758730c)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x12620c09803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfedf625e)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x11b806)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023fc778df)) (.fork (leaf 0x15623445883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x12b8a6)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd613425843) (leaf 0x124818)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x14227c4b88f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x109e0c264)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe619c31823) (leaf 0x10d613424))) (.fork (.fork (leaf 0x720dc19817) (leaf 0xa213c2684b)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc39867) (leaf 0x14167b284))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdc5b1360)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xda1942682d) (leaf 0x13b846))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11d80a)) (leaf 0x17a2b45588d))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf5de4258)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1101d9)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1da3ac668cb)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1021f42e83d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe75c7250)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1e61d439853) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xcd593242)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x102dfe260)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13583a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x17a2d44e895)) (.fork (leaf 0x1c22844f899) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021e434839) (leaf 0x146685286))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x12789e)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x11f88e)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x640a813024043084)) (.fork (leaf 0x12223c46889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xfcdf23e2)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1d21a432829) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb5563234)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x110a1f)) (.fork (leaf 0x15226444809) (leaf 0x148860))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xee5d5254)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d638c6586b)) (.fork (leaf 0x1e61cc29833) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd55a3246)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1328b4)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 17 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1be3646b8c7)) (.fork (leaf 0xea1a432845) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf61cc35863)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023c4768e9)) (.fork (leaf 0xee19c2b837) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdf5b736c)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xde1ac3382f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x10ca17) (leaf 0x11e88c)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x6604c)) (.fork (leaf 0x13e2444788b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12e8ac)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21a433849) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb155b2b4)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14622c41803) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xea5cd252)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1f23a4738a9)) (.fork (leaf 0xf61cc31853) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd159b244)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1422644b889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x105603262)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1c23646a899)) (.fork (leaf 0xee19c23827) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1722dc5a8b3)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23d4798b5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe45c1380)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ce38c53867)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x107145) (leaf 0x120890)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1322240c809)) (.fork (leaf 0x16a2744c895) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xffdf825e)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xda1ac3284d) (leaf 0x13a844))) (.fork (.fork (leaf 0x10b13d) (leaf 0xb956b236)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023fc7e881)) (.fork (leaf 0x13a2444688b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf1ddc256)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xf21d439865) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xf61cc1d833)) (.fork (leaf 0x17e2844f88f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10ae0e264)) (leaf 0x1ea3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 29 0 5 (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1aa34c62895)) (.fork (leaf 0xe619431843) (leaf 0x1338b6))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x20230440841)) (.fork (leaf 0x17e2844f81f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf21dc39867) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12589a)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xda1ac2682d) (leaf 0x125643274))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbbd702de)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023fc60881)) (.fork (leaf 0x15a2744688b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12c8a8)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235464859)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13683c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x17e2ec5b8b3)) (leaf 0x340380600a113c26048020))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe5dc4250)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1de39c638a7)) (.fork (leaf 0xee1d439833) (leaf 0x133e604be))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xcad8e240)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x130830)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 80 [79, 76, 72, 96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1b432845) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023f44087d)) (.fork (leaf 0x14227c4e891) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x144e82502))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe05b924c)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc357f2fc)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x73066)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xfb5ef3dc)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d21c434865) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb2d5e2ba)) (leaf 0x34c2d8570a814e28843026))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x18624c41803) (leaf 0x1478de))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12a824)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d239c54869)) (.fork (leaf 0xf61cc29833) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd2d9e33a)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1422741081d)) (.fork (leaf 0x1b22844c889) (leaf 0x151872))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x106605262)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xe61ac31823) (leaf 0x10e615266))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xf61cc2d853)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e23bc758e7)) (.fork (leaf 0xee1cc33857) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdd5b324a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1141df)) (.fork (leaf 0xe21bc3584f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xbfd782ee)) (leaf 0x1da2f4568a5))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x4f01e)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf75e725a)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b634c6585b)) (.fork (leaf 0xd219c32849) (leaf 0x13783e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1be36c6b8d3)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1021fc3b86f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe7dc838e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61dc39853) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xced96242)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e27c4b817) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1035ff3fc)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 20 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee35c5b897)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de3a4738a7)) (.fork (leaf 0x10a16f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc758723e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x11620c05803)) (.fork (leaf 0x1a224446889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xfe5f525e)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23746689d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xb6d66234)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x11e23445883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x12b826)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd65a5348)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10960b414)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 1 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b235462895)) (.fork (leaf 0xe619c31843) (leaf 0x10d613266))) (.fork (.fork (leaf 0x720dc19827) (leaf 0xee19c2b847)) (.fork (leaf 0x13e25c4781f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3ac6686d)) (.fork (leaf 0xf21dc2b837) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xdc5b124a)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1b43282d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbdd742e6)) (leaf 0x1da2b4558a5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x85)) (.fork (leaf 0x19a2744888d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf55e3258)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11762744c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ba36c668cb)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3545a875)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe6dc638a)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xea1cc29833) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x121892)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16e27c4b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1025fd3f8)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3345688d)) (.fork (leaf 0x1822844f899) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e638c69873)) (.fork (leaf 0x1021e434859) (leaf 0x145e84506))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x12781e)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x11f80e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2402803004003004)) (.fork (leaf 0x11518f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xfcdf225c)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d21a432849) (leaf 0x11f637270))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb4d62234)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x10ea1b)) (.fork (leaf 0x19224444809) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xeddd4254)) (leaf 0x2023045f8bd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d638c658ab)) (.fork (leaf 0x1e61cc31833) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd4da2246)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0dc17827)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x132834)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xda1a432845) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xee1cc33863)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023c4778ed)) (.fork (leaf 0xfe1dc2b837) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdf5b724c)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023846f8a1)) (.fork (leaf 0xde1ac3384f) (leaf 0x13c848))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x11e80c)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x5d03a)) (.fork (leaf 0x11518d) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xf95eb25a)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xe21a433829) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb0d5a2b2)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x12622c41803) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe9dcc252)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1e61dc39833) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd0d9a244)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x4207c0e81b)) (.fork (leaf 0x115197) (leaf 0x1508f0))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1318b2)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(filled h 28 (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ce1bc33847) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1da3ac568ab)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23d4798d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe45c124e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021c437851) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x120810)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x12222408809)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xff5f73ec)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1b435865) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0xb8d6a236)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf15db256)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xee1cc1b833)) (.fork (leaf 0x14227c4b81f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x10a60d418)) (leaf 0x1b2354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba3646a895)) (.fork (leaf 0xe61ac33863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0xbe15c27847)) (.fork (leaf 0x17e27c4b88f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xf21dc39837) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdbdb024a)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21b43282d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbcd722e2)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023c460881)) (.fork (leaf 0x19a2b44688b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xf45e1258)) (leaf 0x1111c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23646a859)) (.fork (leaf 0x398370680ce18823026) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ba354668c5)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xf61cc3583b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe65c5388)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1de39c53867)) (.fork (leaf 0xf61d439853) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xcbd9031e)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e27c4c897) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x10815d) (leaf 0x101dfc260)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 19 4 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 23 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1be35c63857)) (.fork (leaf 0xea19422825) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1c22844f89d) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1021e43a869) (leaf 0x145683504))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xe0dba24c)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e639c718c3)) (.fork (leaf 0xde19c2782f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc4581300)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2102202402803004)) (.fork (leaf 0x11018f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xfbdf03de)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf21a432829) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x11a804)) (leaf 0x1131a7))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x13224444809) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xecdd2254)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1e61ec39833) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd216424809) (leaf 0x123896)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xda19416825)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x10aa13) (leaf 0x107607262)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 17 3 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xd219431825) (leaf 0x134838))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xd219c32863)) (.fork (leaf 0x1be27c4781f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de3ac7386f)) (.fork (leaf 0xee1cc2b837) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12689c)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023846f8dd)) (.fork (leaf 0xe21bc3382f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc0d7a2f2)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x5a034)) (.fork (leaf 0x10f18d) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xf85e925a)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d21a433865) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1de3ac738e3)) (leaf 0x10e1a5))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1298a2)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x122814)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x10d197) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x103e003fe)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(bitC h 17 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ce19c31827) (leaf 0x11462126a))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x1ee39c5b8a7)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfa1ec3983b) (leaf 0x148689510))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe35bf37c)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1021c43786d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc7d8830e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x14620c11803)) (.fork (leaf 0x16a2744a893) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfedf63ea)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21b435865) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb7d68236)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023fc778bf)) (.fork (leaf 0x15623c45883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf05d9256)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x141852))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x124898)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1622b41882d)) (.fork (leaf 0x17e2844f897) (leaf 0x153876))) (.fork (.fork (leaf 0xce19431843) (leaf 0x109e0c416)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 18 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1c61cc33863) (leaf 0x10de14266))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xfe1dc39857) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xdcdb224a)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x10d1df)) (.fork (leaf 0x1da1b43284d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11d88a)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x87)) (.fork (leaf 0x15a2744680d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12d82a)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba36c6585b)) (.fork (leaf 0xe21a433865) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ba36c6a8d3)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe75c738c)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1e61d439833) (leaf 0x13666527e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xcdd94242)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xde13c1780f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x102dfe3fa)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ba3544e895)) (.fork (leaf 0x14227c4c821) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021e42c839) (leaf 0x146685508))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe25bd24e)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e63ac71863)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc658523e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14224447889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12f82e)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1d61b435863) (leaf 0x139842))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb5d64234)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023f4768bd)) (.fork (leaf 0x19226444809) (leaf 0x1488e0))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xee5d53a8)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1d638c5586b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd5da4246)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xee19c1b827)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x152874))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x108e0a264)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 17 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xea1a432825) (leaf 0x110619430))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023c440871)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x144681286))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xdfdb824c)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xc2d7e23c)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x6704e)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xfadee25c)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21a433829) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb1d5c2b6)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x18622c41803) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xeadce252)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f23a473869)) (.fork (leaf 0xf61cc31833) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd1d9c244)) (leaf 0x17e2e45b8b3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722644a889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x105e04262)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c23646a859)) (.fork (leaf 0x1ce19c23827) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x17a2ec5a8b3)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x128820)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xf61dc3a873) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc9d8c240)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x15222414809)) (.fork (leaf 0x1aa2744c895) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xffdf83ee)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c237c6d89f)) (.fork (leaf 0xda1ac3282d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb9d6c236)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023fc78881)) (.fork (leaf 0x15a2444688b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf25dd256)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfa1d439865) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd95ab248)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1722dc1c837)) (.fork (leaf 0x1be2844f88f) (leaf 0x154878))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10ae0e41a)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25344d8449f919e268a24ac7030dfd124e32e87030ded121e4ca84a107fd12066d484571b5511ee6ff82331c0111e636386c5043911de36186c10439117e2f4899088bb266c0fe825c83ab07544ca416382c6064c110445b933619f4398426184c2266a12ec25d133511662238a0b089110fe3fb821c887b267c19b8a09066510ee3d588f6866f0cdc4cf4439846614c2133c267133510de27989a4886b264443785e8884b0bc4175821a87af0bec1eb442384521adc328864c883705442204415934a1adc209c943125d102611486510cf21932200c26713fa09821ffc1cf13290fbe38686a10edd0fb63a1874913610fae49a89a487d317b44c843e790fa220c4d843e390660f8a1f2c36306ca086a1f1c83704410f7e2f8899087af0bd410d43c98202040c10f43c78a2e13ba1e2c7db0fbe08721d6c4ef074b0d7c1ae821a83cb20440f2881487430f541f2839d8fb2216a1c1c33d0686087a1bace211c610a9e1538c7a86e30a9c63c436f854e31da1b6c2a718e90dae1538c72847f08fc5c64369847e2e2a1b3c23f17110d8611f8b8686a708fc5c2427b84f62dfa1a8c27b16f90d3e13d8b7a869b09ec5bc434b84f62dda142c28516c10d261428b5e868f0a145ae432b850a2d6a194c28516b10c2e0058b5085470a8c57f430985462bf2183c2a315f50b9e1518af884fb09f456f429985322b3a172c29915990a7614e8ac084ab0a7455f42459562091412a8aa285c7091454f42e1931e1e4216fc98b0f050b764c5865485b7263c2d142d9931e168216bc98b0b250ae615c89a085ab264c04382d387b603ca168c35904350af64cf849b05770b3c19742af844e16ec3f285b4855b03dc4c942ab991a323c154c2d1133d0a9e637800118e10a960e58994853f2654025899e851b22ac456821c850b2d541148b5684f72dcc5ba8155932a055433089a284972d8c4f48b6483132e3c5c88189132908fe5c0822d170508e65a08b3f162a278c58b400b9606002c15082a3167608e45778aff161e002c151827d167608e459e8b23164a2c5458b8b0b15fa0a945764239965a2cac57289d715cd002e15382a905462c041508af3053e2b8c14c8ad5051a08fc125827b050a08e40058e2f1c5a2992005c00b14e508e611c8a80850b0a14545427b84f62a62125c24b155108fe11f8ab8851b0a3456342a996062c4a153c2a3054209f45938b29162a2c5c5818b0f15fe2bc4152cadf15ae274456c4245848a2a341118a8e848b091454842a395ea08ac57b42a184fa0a7c570427d85420a8c13e8255048a2acc55a8aad15422a8c54e8a9102a62a3a151c29d15850a8614c8ad0853f0a7c14e828d15890a7e14c8ad2853b2aec0018abc85332b241138aca851b08fc13e8ab6847f092c11f8aa6849709ec1258a9684f70a1413d8a88850b0a141468e2d1c56298a146c00b14e10a1611c8a7e84fb08fc12a8aa4847f092c11f8a94849709ec1258a8684f709ec13e8e2b1c52298213ec00b14dd09ee11c8a7c84ab08fc1228a92847f092c11f8a848497092c12a8e291c4e297a12ac00b14d9092e11c8a7a848b08fc5418245049638947118a5a8497002c5344245847229da11fc23f048a389c7128a5c848b002c535423f94f208e64c68a748017262453340098012289400542358012288c00542338012288400542318012287c005422f8012285400540078012280c0054005800a2704003422d800a26fc003422b800a26f40034003800a26ec0034001800226e40014229800226dc0014227800226d40014223800226cc0014221931e262c4d6421f931a26244d5421d9316263c4d4421b931226344d342198016261c00442158016260c004421392f2002a108c9750015083e4b7800a841b2474005420b9136002a104c899001507fe44b800a83d71e8400341e58f3e001a0e6c79b000d06fe3cc8006837b1e5400341bb8eea000a0cec7730005066e3b8800283331db400541978ce6001a0cac671000d064e3378006831f19ac00341698cd2001a0b3c64b00050596323800282c7178400341618b62001a0afc5af000d05762d6800682b715e400141598aee000a0abc5750005054e2b98002829f001c2b880048293001c2b68004826f001c2b580048267001c2b480048263001c2b38004825f000c2b28000825b000c2b080008257000c2af80008253000c2ae8000824f000c2ad8000824b00242ac800a82471554004410f8aa60022086c551001103c62a6800881c314ac00440d98a4e002206ac5250011034e25d8008819f12e400440cd896e0022064c3eb001103161f4800881870b9c00240c185ca001204fc2e10009027616f800481370b6c002409985b2001204bc2d700090256155800081270a940004091853e0022047c169000902360b380048117058c002406f82be0012036c15d000901ae0ad800480d305640024067813e0012032c09d0009018604c800480bf0254002405d8126001202dc09100090166047800480af0234002405580d60002029c065000101460308004809f017c002402780ba0012012c0570009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xad41fb82b08d6b08a40c0814d026916d611385b48d43240c48988f88d3f0b244cf469586fa282c1bf46918d620aba030c06100ae0dea346c05900ca0dea2f5c9910bd628bc1ef42639336097c4fa826289f3265c36e8a310db505ae1168455028e076409e816a89e7269427c89fd09e513de27b89a489df13bc4d2468b89f22692220c44113451a2636c89968d0f1b5c4cb467f8dba265a33dc0070edd19de00087768ceb232c4d1467391a6268a338c23312d119be46489a28cdb23444d1454f846a153a074c0e9132117a62f489908cd717ac4c846698e5e266a333c72b1335199600082b0885710ac4d04663845204d21f8c22f07e1198611686748cb7089c03840e381c62642076c0ed13210396072899081cf039c4c840eb81d6264232ac223005107460e8899485d30014174443388662682214c429134110be21789a0885b10b44d0443188622682221c4431345112e22589a2889311244d14447888e268a25ec2310979018e00180628c9b08a432643318662267a325c23512e10ce619c899e865f0cbc4cf464992622692323c93513490026004897a8c8b24b44d246438e62266a31ec6d5132d187e49b89a48c3b24cc4d2461b925e269207ac0f5132503ce079899289e313c44d2461784c6266a132c26513351006200899a8c2b187c4c94611844e16d2306c61b1325182e30e89928aaf1cb44cd43478e52266a183c0090aad05a64d0813f02d2059416e429d868e0c1c5a48b4b16822cfc11c860b060e2d2411c8b3f16822d2c3148b2d16622c6c581829c8c1726440848b2b16622c6c581829c860f0c1c305860d060e2c0c14e8b1d160a0b9c2b4856d05ca09542bb82e31536271c54e460d860e2c5c58d8b030539182e58a8b1b16060a7217fc2ff060a086a2a8c9a512ae1afc2a845f7934614744d18151050917c605c80b5043517be4c8873b0b860fa22f3c8551496216a2f2c995028a07640ea40f981f2264a2f1c83d108a26c2199c99f065e0ccc16185e1809e087a2efc8fb149a23ca2bbc577155d13b62768df48bbb13b46f94307860e2cda2b6c56d15b515a62b48ae88bb700dc02883148bb3265c38286d88baf373c48b8dd0868b33841a28ce28bab305c3848c188ba734c441c8d3287c30a4c1f0861901e9066e42b819b10211726189809d062917063da830110ad16ce62a829318a516c66128c17183227fa2d7c83f136116b6436886705de0c4a2d5c2cf0895168e18d89c5062d074e0e989948b430a4c3ab89951326129c02582a48b3f05344ca4595906a20c44d8459393420adc229842e8b1f12840b984748af719e4340821c853725ac2ca4293852615ec14d89948af71d744c9429393360a4c3b089928af3266c137825e8a83081c102821a866b0cd44cf44458d061a1410e430b93420ff423e842a854311144d14285894e150213ec2230af509ee32e87030df1092e3f287e1043903f64c982ad13aa03f211fc859149e2152005c24b0af208fc13d829916e20a140058b0304fa2c2c1858239163d002e185823905422c8c59c800b16a515e60c48b9a84972eb45d5857904962e722bcc29916da0d441b4834983122e6214cc3490af20c1c59c829905422c922bccb4f060e2cd45958b2d169a2d044f28b3e860f0a645908b03053b09145834299848a09f45864245860e15e42c78299053a15dc122458f8ada2b722bcc56915d515de4cf8995155a0134555457598c2001c63145739936001464e457199521ed4655456f9ac20f746b14501934237142478dc689db13b46f885011bdd13b627689a48613384411a8e12854738640048e1a854309f458882a30ad20a84577427d861215bc2b6827c8adf15a4576456d95ae265c2e28ad883132e3c0c4899b0d0e2e422b5c99503ba00fc1ff456995ca022457341cf967e2d0431e86370441072e2c185e880d326540e58069039d159e115821e8acb0b2417f82b08ac721d443889b08ac3140449084f88abf000417982b50561118e6d484631b5515763f585b90b69156e4cb89430dad063e4cb818f02d21b5a2acc6d3132d155603f821e8aa734c44238d328aa326944968a5112690b461aa82d08a0314044d044f589ea26922a6c9a512aa227c496409b86ee026c1be454393260a7c169899e8a830b3c220453d8c46088229cc73b0e7e264401c80e68a6317bc4c8452f88a6115410f452d815202b410d408f933e0f7419c406b934601ac04784468a570e0c18a45299086212411043fb934214a41fd88f28a5323cc45289a28a4f268422a813d085d0b7e0f2881105720b7a292c99b051e14860b784008a37268c16384530967112c4f68444813326544cf84b30942121c19781cb013201a410f443f8ff210fa285c99b0cee1b1439545038f4e087227dc7f70f4e215a276cdef128a37c2275c99b0eae1afc39744e98e821caa271c7a9115623d226fc9eb03a1136e46a88db1361135645188a10439134e199899e899f2f245ef44cd932217e42f740fb81f6264a12fc25f1335132e23489ae898b26540ea89ed07fd130e6ec82311bb511764cd828908b913066d48dab11c2238c11044bf852a03f225dc0fd1325022604485d3132512e66828d18896f35b41178d6e896337ec25840f793260a3c07b44b58e5e266a259c99f09420cca23dc47b1c0912c623d8e0287bb0f744cf44af92a6) (ReplayFast.packedGroup 6 0x21162288844915309cc13689ae90eb1d743c187611a9a1d8c1b8887491331c0444c48a5914a268a3fbc7030fed229e2e285c301c9046e5a08b3f0236048410f48a5859a12ca44dc89b132522760f484bc91370a3c07948998e0e26c244bcd291a7901ce039865a912b34f46a64891830e0972446c0490f49222606789ae90f715ec47a48758ece36044268d8f10e736846d848719b9e12a46e8484d8aee15bc23d86ed069212c41b4483d907a266a422c44f135d20f613785248e0b1c14110483b852226ba41cc30305fa150241bcbf5181520d62dd86109063000410e482d8b6e184230bc99b04ba27cc30b45818b0209f2411c58b0c4614c240dc3e304421dfc40b480f88fe163a404c99110ee163440048038c46058a400c9910b861d1c2f440af932218842de83e8815702ac057821a8ff7120c01c83128fef197437e47f583fa1eea3f9c90111f91f5e0d189e703511f562e4879503451f4e1a38a390cd11f461e880a707691c2e2e3870b0ded161e2c3827c87f30fe41fb821a8f9f22bc4d2840f881e22944d147cd862a281418c47cb932216fc31083e8892b197424a47c98e721f1e33e87328f8b171c38287c18dfe28dc37d47bb81621e42291c5170a4619123dcc3f313411ede14982890cd1137e4ca84df07fd1e9e4d189568f4b00b405781710ca91e8e09e81a68407269428b84ef0406080410d47538ea61cd433447a182de05d41a3479f84de09e4334479d856a1e6e10d813b080a08043ccc14b0cc51036206840b04351e5e0cf89f103411e560ec81dd043d1e4e05d83d107691e46144826f02de09a2259c4b313451e2601b81dd0349062e017818b0ca91e1e436886710d62644241803906291e0e69f8d251a123442284c9a308a2142422547819b12367a1b7cd7d1ab20dba3bbcd351a8d1dd61a78d268ee7343469347719a1a34823b7cce719f91d0e1558cd08dbf32f46684575997a335a2b8c5750ae11b7660e8c328db7307461c46d98d92301a36bcbf1180d1b565f88c0c86a70d4c5ef418983122eea369cba1177516ce0c48bb48ae72e845da436b869e1b7c691434f869e1b74687434f85ce1b6c67f42e785ce16cc67442e7855615cc66942ab85560b9c1a7836b19090aae1558cbe85cf1b4c17386d918951b4e36986d718691b4e36686d5183d1b3636486d318111b2636486cd17e51b261a986c917c10d4e1a5835317950d2e0c4834b176d06261948189174500a6007800d0446011c21280288e1f0f7444643ef8e86001c1f742358e9208d443a890d129225c22cdc8950b3516a648c85a88cb325943c3465792ca19622d3c96d109914064b6879289db25b42d3437592d6195a122c2450e1d0b8e1228b3105c614045a34329848a0ca41ba8b328987130c27646f389861bca2bbc5770de51db66d38db68ed736946db47699b4e36d23b3cda51b691d966c18d948ec7360c6c947619aa215a23aecd2f1a851d6e6968d428e9f34bc6a047379a5a3502398cd051a351cbe66e8cf28e5b337c679472b99ba33d2393ccdf19e91c8e1b68cc8854f30fc153471d98820a9a38dcc1518511c666098c288e2f3054615471597ce2ff2389cbe917fd002e0058bd68e23002c5ea470f96620ca2122c70f048a2c22387cb0516390a8e70482a286d3381c15143519c1238321a4ce071c190a6614c8bbe85cb0a645de400b8532002c5e0429d85ca2e9214cc70f06920da41a8829d05322dba387c2e517511c361728ba68547382c151447b9bfa11ea276cded09d91bce6f584ec8bbb37a42ee46ed9bce1772261cdc3098515de6e084c28adf36f42bb456d9b7615b22b4cd5f0ad10dc66ae8370896f356c25b856f1acd12de25b8d728dbf342c36eccfb0db733942d9cccf0ae70aac65d436d99160db21b3cc8906cd0d8664383608ae3320c1a742ab86d615c42b98c81055632422b9c573193d15c62b88cac854f3144153434d989e0d32195cc4d065515d662482e686d71b641b58575188e16cc62b45758aea319236ccc310daf306c36acc050da72fbc366cbdd0d932f1c1a9cbb3069706245cf4329968a0b8a0c4c50103120d4c1a58b6716860ca20c4c189172514065978375960a2c6212aca9d04a90c2654d825485470dd415183091c2d0a8e1518e1e86eb0dd428083091c2914061518e1c8987130c6eb85011b99130e2618de08aef15dc6ea85011b9515de2618dde8adb15b46e985011b9115b62618ddc8ad315a42b78d6a8ad312dc6bb437186e215bc6b44371896e35d21b7c36f0ade35921b7c4b71ae10db61b6836f055632621b7c573194d0db62b88cb486cf0d9c1b682ab192d0db62b98ca486cf15c4659436186c20d9c1558c9486cf15cc65143618ae232c21a7c34f06c20aac64943618ae632821a7c571195d0a9e153834f0b66317a1a7c57518d90d361b8834d0b6631721a6c57518d50cae1b7832b0b66316a195c57518d10b9e1b682e70b663162173c57518cd0b961728367053a2dac1a742e583122e5a171c2e306c20d341958b6885c706245ca425585ce15a42b682e504aa0b8c2bb46c79aae21b46aa45ed804a040c027811113220c5443685ec875b269428983ac8d8b269428b83ac8b5f34c469985530b5d16ae4d185130b5515960008564826b08a41fc813b02691b06394899a8abb089c2ae4071844e021403842b18002))) (q (ReplayFast.packedGroup 6 0x252c4cb4a6393d22642416c6a90b9e20b2426c84d160608e45968b2b134e029458a8328909b264458b8b03109929862db86a90b41297e0bb817b043503a60748990947b0f1441a4559947a156252ec8450232047c2974a5b8182087a52acc010baa302c6104a5193222c5c4264a4d9b6215ba525c9d30f29291e01981dd03551fc64a1845a8fdb1fb43f8821c930f1ec43f688568b431fc42e786108b3f167c2d045b1984e16c46008c0a89f7219c3f1898709f6087251cc26513ba0972503c99f066a281c26949858fc6261251ac21b0a5a1952519c58304f928c63f18a2f90d6215a504cc2f04b630b2265cda91b56118c26541f584de068a0f9c1f303ea26ba501c0a10146086a4fcc45708d6268c10f88e113f1276e1e089ae8bb717242ed821e8e7f26e46c741798e721cfc0bc8a028f4f03cc4ed80f48307060c09d89a083071e9c0c189948f4f1e9c27084e71412227c4d14a2d8d7e28ae4ac893893c30df4503837a919b1e3c46647a78f4e250c4cb47a78a8e266c27084e7132e1acc0bc87e313c2198c49c87a7132928961ed899e944721b442b4a21908e19c24f2c99513ca01464cf8995008612842698051090d287e39d85c30bd1280e2418a029437010410f4a158d66250c49c4a0f8d7e255c49c4a0b80060e3410f4a098b3e198a501c039034114ae177852a9403053422049f9800608824fac78f0ced27ce025899293d726540e889cb03a527a6437885693cb012c04c49e3811203ea3e9c99b05261afc3e947a7829a1e9a4f0c13b134127664c8873f0066039a4ebc13f0349275639c873f0345274e156805901e504fe09f89a093a3255c32249c79326040403e80f880bf039402f80e683ef26940fe83c683e32f0c5e281f103ee087a4e2c3db010e0dda29ec6210a7927060d0806f034526fe43788589233041408389ae90eb030c10f404d809a267a438c17b0341213611c832912ce2caa116c22d04411b1e4a1893a8613268418489188baf0c24363887119e2340c6758874853b175c5d88995173a078414e8bb917991d86184884c8e1b1b1c3b0436f90e21b1c1b7456d861215b225bc6c7096d15c62eb870c855722bc2b842558bae22bc12a82ab19ad0d86457836086cf22bc1b34723915e1c8a172c5d705c926f62eb829c831309542eb81888533175c14c434f84aa22bc2eb834f1a411d0e12a85d7115e1d0a36cc5d704aa1b62366c5d704aa1b321b5c255115e175c1b542e784aa175c45782e719f916ce12a85d70b650d4e2eb825506a50d2e2eb825506950ca62eb8255065108e62eb825504711b262eb82550d92303238ac00b0e291c4e00587128eeb175c45782550ee915de184857689870c2426146f386121bca2b7c3090add1d9643887648ec721c43b143718d8e0dc22b4c6c71aa615a24ddc8711afd26e64388d80936f06040c2821a936b266c13289e104cd26ce10e89ab0efa20424d6c48d034200e401e845e81d303ac4e180e89027204c523881493571fa43f5821c813f0e1c04f821e926f23bc333445b90d624da1c7c6bf08b50e1e1c3838f135d17162e2899693530bcc17c821a934f2d043148b3e933b266c0c38999851209924c7c2550bae2ec41a9498d90d6215a4c5c33f068226ba4c4c383058a0ce24c3c7ad130b219c42b457f8b3a15fc13e4983933e33bc1a2498190e21b1c6c389a1199a267c6618cd519e2340c68a8d291a7a35341b88d811b1e25f46c58d7f096e352469c8d251a2234044bfcceb068925f61848da3122e1db4379856f12f711ec4bcc6ed096225ca4bbc6f7147a1bd24bac549068d09163ab86bd04891ab6356899690f7242443d471187ba0cba005c5d70e22002c0f08bae80170b9400548719af21f3c6bd45d793422d8c09f8b648613175c4d1887113290956184803d04a925ce70782a292e3172c308496f80b2015c074496d814a05ec4a943eb934a255c44f83ea893705f424d8474907b05ec4a64285850a268a254c4a9093a23da3d1c1d90f451a364cd80a510790186030868d01d925ae4ab889f127125a61ee888507011de63bc878b0ced259e5a08109167d03464c983dd13362594147865501ee0344130462d8c5a19b24b2c049133d257616783cf0701256e10e84d50cbe10224a9c047129b00b432a460d8c2a057c3064945934a256430e494192b2147c1c0493f9322188c2c588230cd728b4335493d8c4a189c4d848239046264249dc2b9126f170c4084935893a11d2499c5cb0b6924c624789a0925f2644312874507bd24b62c8817b0ca924964ca8049132a129c0a881850549247e4cd874d02de09820c9c63d03261a2248ec0310ca9246e03c80728c5b0734337462b8c5a18ac4d848759a02345c694887480ef01dc039489193360a2444849199b461db442689179b6236cc2408d971b3924363bd86769217268c0a3845508b123fe5d8857285c706d43eb42458b961bd211cc24504720b8a47ccceb11cf330466a48e582de112246dc8ef0c3507865e181e11789235669883931a65112610f879500661f5a150c9a30542282422448d39b163672468c51f0a261872467cbed17e923361548380919703ec04d83c88a5334c42948d329193242447a48c3859a110245fc77d0ced07ee18182fd043507e60fc81fb043522f6328821c9177266c137816f04c122be63e82b918fd) (q (ReplayFast.packedGroup 6 0x1cfc6d04b37807a0c4a59ac6dd05552cce4cd828b1512185a598c03d0bd12cbe4cd828b0176185a594c28b02fa09bc052854704d12c9e3ca813d03490d2e5818993165a259c1a54b25933e0f6c0258b20964708743f686769643267c25082ef065d0ca6581832914a12b7e5fb8c0b15bd2c7e4338b1d8496215a58dc74d19b12c663d487af04392c4e10d8085810a0dda588ca1909e92c3e35786b104390ca61948239134e2cb2586c867103128064d1840d059e2802585c40d0d692c26341864c9493127c524866c960f0ae43f84025804a013c18b43bb8a620fa4513803d013206821dbc3b707752bf603e8afc90e300b4438484392861aac468422d871a210c116447791a211da582c32b184230da57ec3930d29099e4cd828b04de100413389970d5a104a57dcafb0c8917662ba89fe832717640c94abf827610aa1a6c5c315f90cae566832a854f2b3438b8c11054e30943918c3b0e5e0d3425c874d0e6e33643868cef0ece340c55f876085572b341554b01959a0d3238ecacd0e392bfe56682a68e872b343a142e7959a0b9a57ec94310212bee520861e86f721bc430407f8a3a01fc1bd422d845a087a160c2c10cc90c2625b83091b0e362a57cc99b0512097257bc0b9008a1952036c9a3059e16ac036844095eb21bc42b48919336151c448496987ba25a45788a5a95e705442264af1870201741bb4aef8a26147c3234aed809224b2324c9a512861f743244aeb99b6260a574c65113ad104e4d287e308252b9e4c9804b11352b9639d873292e73444695875d0e1a1d9c2bb847b12e612c4376856f1b62368439f8aa31a7a1e0c571c5d31a39233e61285b10baa233a570c993009603f2247c48f0f9e10aa4cec86d077a1f8c42b4891933626744ee88908d472f0c3518bc495bf308c5f586d693f336a46d588e313f12b7609f842a8ff721b443387fa95b701b42254ad980f612ea56bc48d134129163d98a44939b1eac4338856866b267c19c89cd06692b5635b86b904392b4e4cf84a700960cba4edc3c313b52b4632f864c959f1eac4c2496b8d5625aa20dc41b134518e60aa865f132a268c25384408837129c20d445b94d6265c4a5845a8c6718cc31c84c08e0f254438386f8959b311404c8c4285330a645d88bb8959733e43f38cf693f336a44fc8daa84f309e44cf4ac9932e1acc4a185c3027e1cec31e4ac78c5e18c4110460d8ba218324a9c3b50a2b0efc1dc89ae8837268c28a841a82ff05fc4a94ac583be076c4d74ac38b72184251dc9b10e0e251c3444a1791fa28ec479444393460a1425382cf142e110a560c5411516198a55fcd151b6234a46d08d3d15461cfa55ecb9d0da62f345e781e1175e15ca517c24b145d2aee3f38a2e8013257c00441938326088255cc29305121bea3e3c7570f8d2a5e22287570e65188669c8d3b0ba634743b843bb877626ba2dfc9910b7e18842984a458fde221442a49ff99d60d144cf49df9336097c4ef82648e371d5c1a3440f9346144c20782848e2f1c6c38b8c171832303c4ff8c009373219c3f18860915f004400b82d105920f3c1bb4765934a186c522861e8ec72cac58182388ad315a43b243618ad21d8a195c32b06c10b961728bd085330a645e9476593721d9225bc9b91b210db625b8d351a950d9e1b388af06da332a4ddc367198d1d361b38cc4896f12dc4dd43719a9e0dc2256c0bd152d09e625689948133265c3a68279132101460288098947b04b451e4ab7879e0f7455a4a8f8fc62852546ca8f132d298e3ee8a8c947302fc0568a6293b31cec4ec47d3851e1f4a1c7c38f1335254e0518952923f1cec48f47f58a921fd23a9c75313350bee35885bb0c21062e17d818a92b704bc4ad494d808a25324fcc46d13f120f651c899a87ef02b441e42cd87ee0d54166855e8da715c43694ab590d6216a07cc99300f603e22d0c6a90b412ace3d987b104392ac63ec87cf15160fe44d289a312862abe4aa861e955b264c07d89df01e912262448485135d2aae4a1861c9553034c4d74aa78d66186a552c66504352a8e6a68370882b2694456841495431f3c44f84f0953f061454ec0490ca92a6e05d80a5073a264254cc9a50fba250c355894495231f745484a97817e086a54ac98b06352a4e4d2854909e916d62dc85b48c9725243254a91851a2a32547c64f0e0619fa546c94314571aac51540eb92b60872071c0eb13ba038a545c403080a086a2acc9970ab218f22d0c5bb0b41256e09681290d4e256a1cec86b07392a2605980b70435272e4c980f9139603ea386c70d0ec52a1e16789a2929b028c0b8894c950b0d2c1a984cf03c22eba026c04d13292a0e435885a8977264c07c89cd09752a0669c8a7f9376352425b4a7d8e82290a53dc10b0c52264a53cc993009603da513c99107d2289c2984a778eae1cca35dc6bd0d76087253ac021003e2d0459f811b021626444d3899294e71d5c4c94a438aae290c3334895912a0dc23bbc4810982268a1b7c77706dd25e64c983db009603ea3c0cd8d1b4625f43b68d850aee1e0423d8db312f129c64cd87b10f661eb410e86bb0ccd29be4d7849903be0ffa4bcc56f12f11eb63d884448a071eb42814a6d933619a41498757132a264c02580f494d726942788a1109ed29a634188a311e5299e4358860835306a44e481a694cb042431b89909297) (ReplayFast.packedGroup 6 0x1d9c39f8bf19b4236c42b786f297df0b0c19b4be9934a2b542094be7822a26ba5f2c2c90cc901e61c3807906fd2f8e34286bb088a089c5618933043602244c980b901e50c6617683b713160c6254ac2ed15292f86578838297bf0bb432a803117bb0e6c189424d849a0a041db83b4939323e45bb431b8636272418c4bdb8a0a2bc205ac0b5010603ca5dec36106e221ce3b3873f10e61d82310c405151626a44bd43b98ce2211c1bf42c188d611b410f42879a263494684862084eb26841ab89930fa20efc1dc83d1014e253406a8bbd158a24641438275034e272c4e387a3089204ec04182c104352f6627e8acd158a2f5e13a81a297ab1cd439e89d5136208cc5624bd380fa272a0c5c0450146062a100c2010f3113b6276859692d7250c4b54029805e00a25e8c357077a02c41da4bcb810e1e9a091c12312312b2e4a58acb09e204ec1f24bc990ce1eac4304bc79292251c4d84bc1843a17362e682fa96f32de43b78344977f26bc1df854e942b227c4aa8a14893f1b7c3b741bf8efa27d20dec1bd093e06fc40b4bbd86ae0f4406a89529083210433841eb8786153a0dec1eb037a127a5ddc3bd06252ede3d38992954f26944a18aa6976b274c10f4709982e1c2460c409184ba024412f467593461e3433a4bb3928625aa5d6c99b0cfa1acc33345eb956628c22c4c5890c4617aa486c78b12192eae1ab83bd0fa11f1e35f87c6911310cc217894b111119d64708674878f0d5c1e34ba98d7a2e5a5d3c99b0cfa199a5d2c29310792aee1ab8aba97472654250899e974300f40644b9f82c20fa247ccccd133e32e41a288f8973715042774b9990d617a25cbc5cf15851ba639d86e50dd21ccc1578444972b235410f838d9a620e34699497f999a267c6618cd512fd282e6988d3311aa282c29449338b7224ca132c09904c92e4e5598b91910a218259bc3b7166d2e3e1dd81e50a792e36476861a971717ac01e8af78d962bdc1f44b898a7a0eea5bec6ab12ae18724d9c877136524b65be899a84ff266c135827f04c903464cd80d112ca24b42f44b8796f21dba5c2cd31071234ca5c1c8d911be26c25b7c9a316de08725c0c13f034d2dfe2c285e896fb09ac140826494eb1aa44994261933609ac1408260818b0edc4d7831b018a0ed232ac0310caa0c9418b4025967e29d4012821e96f723643394b498dd21b9c3374aa98dda12c2064c313062e03245544b03934a13f428384f6959b13f427f89ae9597252c2154a518fb2221455a474396922c0c58a899113262cac4d3874294532c0c5284973945225ca184ca2906112a165a48b0315091e065148780854f2b2c51482a692fb28a44be45d7959628a42eb498194522b2c4c0498f96922c0c4c7476194521d823b7cacb0edd09565a48b03159a0952398cacb0e6112e656584b883132c0c0c4434f95962c0c5a48acd069d2de65818b490e851b665818b490db11b365818b490d990dae5658b4916062b341b545b3960616ca1a9cb0316920d4a11ccb030471133e5a484ce8d932d2458186c88e2b2d2438a400b9692002c5f38bfe8eeb2b2c5a48b03159a1dd223dca2908f512c651484b096ef2b2c6804b7596922f925b9cb4917c52dc65658d0290f3164443c831a8b2321dc2c885e896c7170c39d8b6302c217a25b1c73b0bde2d8c2f54b6f89aa197c3374b6d9346162c2c2822109aa18b25a5c9a509fa141434549fb934a1a2c4fd84f0966307945a5487990f22cc20b1c1e502c52a561db8a948e0b1c0c3824b6b90d6215a5b4c03100512d9e03d80f496c700f457bc8790625198e09d866295bb00c405c8028930b1a2427c894b15b925ee0188af6911304fc31e48438e7621ac0b147bb885e222406cc42b01b210ba06ac9a1134a13f434580d508650b9e5a48acb1606333417346f394521bcc4bd44798f9e227c49a89a283f307e43dd43eb800e26ba187cc2317da1b5a063c99f015202b44d083f904a6096c1678995094e2d9c4ca84a7130a095c12080b1014a02b44d080c710da0b3c4c9899d0fc61ed442d808f06860c3c1f58513132e2d8c52d43eb84ae090405880a9015a26844c280c710da265425387e310b60b3c4ce87b50f621ecc23c871107f20fac0528993132e296a1f5c7d7035e265c4a1884307d60a125b3c9a5075a29ac289814d089a1ad25b1c88516ca27041d2896896c32d2458185b303c2133a2c0c59d0b0126164d08985014a264c1208257056a14b44cb8b6514b51b6e36d832a930b096c05880a9015a26841fc848d04a6267c5b0898516c6283401c831096c7096c05880a9015a26841fc848d04a62d844c28b6296cb00e45ac4985959e2694289898496c700e41894b61934212343da87ab062600e25afc89f0aa12d7649888f496b70f74442837896b304ec5abc48d0341296e3ab87c98d4a1f22027c065009e296a1ecc3d9060d2616433898510ae1f9c277444d883e11325aac48d06212d4e4d287e315552d46137893113421e8c4724a299452268c6fb89631bf128a66fb851f1bf11c4e5a48be50e2516c660885b08c8f269444f86468d970fa451483de82c71b2c2f785e902c2058a5a7c5490ccd2d360ba8994917b160c45e4b4b8c7a058c344479982761e625a4cbd90d5a2f6a5a3c9a506ae2d1628b8b11934a2c442774b43822203d259ec027043d2cee2a4861e9673)))) (q (q (ReplayFast.packedGroup 6 0x2c545c58a850daa308461b832b11f22ddc6028da91b56237c47088d90a7a26c410783e8986705bc01c826f186620f2048c9a5133602444d08c67169a31ac4cf449f9972267c6668345093d31ae102820713520d5c2468bdf0a822a2c5f24c67934a266c0488c67169a26844cf8c69891a0814103842518d20d742018be498d308142a08a89180d319e4cb85d501221d8c65c8b9d137a0a643898b7517d62fe438b8c2f15fe1c8c4d2899b03fa30046078c2518762c043a68997157a2dcc5fa8a55186e0cac6608cdb0e4e2bac5b887311a8a27f46f28d1d1b72267c66688f9068a2ddc68b8d290eba1e0c5518569061229fc143876f0dbe0aac36e8c390dad28d601c87b50b46267c1928c4b146a307e1d28be48bb332e42ec48d791ae24f25cfc1570bd1099e5cf85e8812326944cd82670a92307c4cb8b4d04ce266c4d2854917d602441ab81f7134213bc5358db91b0e12344cd89a50a9231844c885c31296365c4d180cd1b5236ac20f88e310d62e3a60fc9930176185c1478994983700e424689a5180e30fc1d283c1159a26bc2828436974304f43dd49ff99722e744de82990e262dd45fc871715fe1c8c11c8abd16e62fd42d88c3b16021d344cf83450e5a333466c8cef16e21cc46cb89a31a3a300452a8c37065623e45bb8d17180a34a46d48dab0eba1e0c47188e10e1a2a8c0e789fe952732e45ce89bd05321c4c5ba8bf90e2e2bfc3918239157a2dcc5fa85b118762c043a6899f068a1cb46668cd919de2dc4398848d1a3a300452a8c37065623e45bb8d17180a34a46d48dab0eba1e0c235846d0e1a2a8c01289ff8e7e2a144be86d71b161b7460d4267997230bc5ce89bd05322dd45f58bf9132e0a745b98bf50b6230ec580874d134235146f289a50e261c5c57f87230baa365c4d18d1d1b72267c666834519b21cb46778b71132a1cc46c38c691b5236ac23688e314161cdc3868d091a2a34a469e8aa30e7e25f46c58a7f1a7234946338d1081232d344d2899b0122264c133854901760974147899484cf02444c987cf169a26944cd89ff04ce264408789a093ff351465c8c2f173a26f414c8b7517d62fe40488b2d04722af45b98bf50b6230ec580874d13262d346f287130e2e2bfc391899b132e17546cb8db91802295461b832b19822bac66d8b710e4e1cc44ff89a501222684087899a93ff264458b8967150a1b5c36e82ab0aea27fc5bb89a118c6105c6c38c1e84cf266c0528266821f10144c98403151212345a6899f156e301c545808315ce2652048c9a5133602440878549168e2682087cb4d1336265c2ea8d9713462fac14e8b7317ea26845c48d8718d102465a689a51336265c4d0848d1432100c2028c6b06ae15242568a9318c2024412f810f0a0a264404c82710b862e84176899e98d732e461789970baa2e744de829916ea2fac5fc8c01181e309461d8b010e9a2d346f287130e2e2bfc391899b1b2e268c6dc8d45053a2dcc5fa8a55186e0cac6608aeb19b62dc439387311712361c60288f916ed2e2e4c885c30c4a1d145c54c69997230bc5ce89bd05322dd45fc85b118762c043a68d451bca2694389871715fe1c8c6dc899f199a0d143978cd919de2dc44ca8731180a319e5bb88f9065630dc61086d5187231963b183290d1a2c5261ccb9d132a2ec40f08c38974326444358ba108bd2e262468da91b56105c47188e118c626442e1886b1711318e1378b5698c3266c0588578819b2694282810f133615241ab8cb9185e17545ce89bd05322dd45fc8c01181e309461d8b010e9a3794389871715fe1c8c68e899f199a0f3c1a282ed0e5e33645e88cef13222c545b889a70b860ca43988abd16e62fd452a8c37065621ac47c8b771a2e34a43ae878306c21d9c3b08db11b421cfc1b882870ede1b7c15586dd0dae2a1459580bb13be1e4c048809904e20edc22f80cd1741317e66a8c4494e7317c0538a7298bf02c41a34c5d8f2a1f5a62dc8670f56215a613c3d1184d31666988d3307120e444d74b5780722d5a08ec11d14b9315e61d8b0098ab21b461f4c538d4a1cec3344c518d7a111435d8757068d313e1918ab70b462642626c03917752f365e68b72987f30fc1894c4b815a301a589c2d1162531261af8c26810b0d7c0424c478b761aa2622cceb16ed310e01c81f498830a5416a4c3f863e0c42511cbbb14460c4a61cc573099d30d63d287ab10ce215a5edc79517b62b12603c2f10ca910a6215842909a2301a619c1b5034530c61ee832310b621b418d46a98d5225c2615c6a9055d07ce6988d33172a0e441c481f298530cf417449819b0e260c5b88d151a3a34a43ae870d1b2e268c4bf898116ee34c469988d5180a21244fc4c2781060dda35ec6bd12650b061608daa8cc31c0c3304c23899e2fda247c48f11ed307e6d48c04983b133c36b422d9a6234cc46a822c96bf15245af89a498370aac53f86df0ede0a1a60cccc319a908b6424822c982f1b5c59a4c159a4a304e6758b771a2130364bf8b769813267c161833d066d025628b8a89010e0d745f2809506ed0c3e5fb830e980f023443a4bf18e7e37945f8430f98022954605830e980b347468b8bf28aab0e041be82c30aa9300e61b832a97ff133c5fb8c0a90eb0e04578887497fb00dc1a183168db32c544c889931656269c36c4bf39a521d743c1870d1546) (q (ReplayFast.packedGroup 6 0x9341278b2d132626840878991091a361c6a28c2d162e37942ea8d9717d636e43da85a3189e0c9454980870f4e0a544ca42598d9e1b4440a424f8eae1ca2126ccb9173a26f414c871316ea2fac5fc8717021e28a455e8b7317ea16c438e872300c230b461d8b010e9a0d143968991007226842468c3f1a1212e46668cd919de2dc41e083c31a8a37944cb85d51b2e36e45a68995187212ac36a8c21186e0cac47c8b771b0e301426580d383b62f5a030c10f1322269401289a300c22d7c091899e80c3009408789971342267c246899104de00e44d280d3187e2d341e183c110da26545ac87d71896215c2558499074a2b143da806117b2141404a84f4841f2d344ca87d702c706d41344123879e0bb45e840d3891a264401c89a50d4a30fc1e1886d10b6215c1ee87b50b46034c19283f7012a01840b182270b761aa46158a8b132602245358aad0f4e13f409141638f66268c55984d515a204fc631816f132901863da8991091a168c19283f7012a0c84137803904b2096c4e08b5907060e94030891b09a228d2087c0251342043c0b189a5091a265c39d86a50cce19a44ca8b4d05261d5c107894b049a267a107c9970d4a1cec33386850cd2170c4d182790d12156410786e50dc213543168843077a00e461f899e849b264c1e88357091a0bb456e89cf016a18845f2842b049304ec10d41cd875e0e646268313007a17a20b1c9a3021e00945af89a1132e170c39d886b02c6252c4ca816f039a267a0b1c02510d6265c2e1873b0d4a1a242ac813f132a05bc631816283e3013416d41cd934a0d5c24683cf05da050c2558499189a29ac58885e90806101428284ad166e09340dec26b04d1043e4d08997004a1cec6f286a50baa365c5f58db91a8a2dac4cf87b50f661ec46c38ab70492267c55b8b6b0f6a12344cb873b134a1a94087899f091a2dac3da8bfd156e265c39d86a504860964127825b0caa06f45b587b1091a265c2e1873b0d4a1a0c22281f1044e2a2c4c241bd8e6626543ab89cf0f4630245da410f837a252c0e68b6b0f62267c4d28b4d088a1af44c9810f18d229aa0e6c733132a1d5c0b7899318d229ac2018405151219545738083151506f65b587b10f66265c2e1873b0d4a268c13c86890ab21ba409f82a7027e2dac3d8886b0b861a9413c8b4d088a23ac6318ac310861b9c5a481cd03790a9e39989950dc61b840b7869118c613543168842849330b4538866918a22b0c4ca829313262cb404486f1139e2a4c3d38b14841f2b0c371866883e31a945b5899f0f6a2acc61886bd158602243718c5304b62b9c4ca40259346265c4b58024819b02c401c88bb036a07d2012c99b134a00942a4899f1342033405d81430c2e0a3c4ca40cd933600944cf89a117d626941768549079e2f444cb89911b72264c4358d87028603340b78994819b26941ab8b11168e123463089910b86266c6cb89a3133e03345ef8da91b562e2456588e314d6107c5c7414385da31ac0bd809481df266c0b789df013217a204ac207040a15045458c1e812302642ac40259342123404889a5132e2fac68e899f004a264458b8a2900722af461f8b7310da2fd407780251322269404a868d132903be077868d132903be684899f068a33346a28de5185e175465c89a3173a26f414c8b7517f21c4c6dc89931656311c0f88b41167e18c431784c110ae35142ea8d97134636e43d98ab309aa1a9c568864f1b0e14a41534095934a2684246899f004a264401c8c3f10da266c1378b171a8a02446f28c2f132e17546cb89a317d636e44c98b2b188e215c55987b50452228c3538ad117fa168c627813f0642361c0d08871033e2a4c1d284290a2e021450c8be514bd00964d2820f004a2c543468994804b0b546dc8d1d17d6265c2ea8d45134209244d189a50122267c107832d165a08e455e8b7317ea07c459f83db091a3794617899b0f6a361c4ff81fd0516025430b8013001e005c0bb813b01de2b04604814300490cb62468c66841f21ac42b8beb0ec62af45b98bf51326265c6238b2b10d626842468d4501223794617899b0baa268c13c8db90f6a1ecc5598ab509aa1a9c568888710fe23ec09f864f1b0e083c631816f132907c665c8b9d137a0a643898b7517f21c5c6178aff0e4633344cf83450e5e16c461d8b010e9a33646778b710e62379454286d5184230dc19588f916ee345c694875d0f062a8c2b4830914fe0a1c24f82ab0dba34246888d251a7223541c681f117621b32124c99f1342123404889a51336268c4cb810d13fa14dc55b88d918ce0b543da832d007209bc4b685a3014a30fc069832501b603f455682490506020c5ac8a8b18350cb64d18091134a0b546c389971342123446c8c67165a267c6a28de5185e266c2ea8beb1b722c544ff89a5156e27f43da809502ee10143cc899485ab21ac42b40958516145c04a82d5008e0cb41d289c498cf21ac2e1899b188e215c55a87b31566181426a86a715a2265409f816f0d1a0eea46cc99b10d626842468d450122379461789970baa268c5f582791b72264c5958763188e215c55a8abd0f6a1ecc559888710fe2dcc26a86a715a22fd447d813f0c9e361c1078c6302de2652107ccb9173a26f414c871316ea2fe438b8aff0e4633344cf83450e5e16c461d8b010e9a33646778b710e62269c2e18d971346) (ReplayFast.packedGroup 6 0x1a9429a8357134222843e7810d133e0f3c24c89cf0f560e2453988f712621c6c4c9837b132e18bc0db89a3069a228444f89a50d4a0094068810d0f9e15244ca899f0932273c1c4871b01c10dee26a8223075e2f941a3829315c202d41bd446b8e762d3a1c4c99f088a08dc070c993014e089c1e7853506ae26841d78691186a2f94044821b139604ec082810712322b34282842d01c227821a6c1b7132e1a943178997036e0094068834d0a46265413c85df13420bec4cf434d869a009413c81b7132e18bc0688aa70bbe1eac47e8931132a14d408683af08d60a4c4cf8993129a029c1e889a106ae273c1c48ae1016a111408281071516000412487ba88d72e744de82990e262dd45f58bf90e2e18bc4cb81b7154e15246168aff1346009414e8b7317ea16c461d8b0106ce295461b832b13761754600834d165a08e461c86d70dba0aac6618cdb0e4e2bac5b8873112fe2ddc68b8d1d1a521d7413c80d106ae177c3188de50f56361c3c18361132a267c4e78ccd1326259c05383d111fa24c44d081e1176214d40868d971b720ebc61a838904a2314c58b8b79050e0dc439f8da10eda15dc23d8351054612c4376856f1b6236a46d5846d08d622dc45c83c913c625da17dcb4d154e273c2dd822705f616440448c35115e1e6a2ddc3cf169a11141288001055202142c88c350f35164618185bb03f50e264c989a1044e1a44545808917ca272c1bdc21b020a041c09d87ba869b009413c81b7132e18bc06889a3154e0d5c2ef85490f5623f44808905126226545a68535021a08dc128899f079e0aa43ab886710c21d4c334888710fe22644d8894712a21bf437d88b9011200e4338837f07122f52171cd09130108de2e582fa836f268c0db889f133618bc4d2854901a209bc058899504c622ec0e48199133d06de068899b04de18bc0588997036e1ab411b899b0a922694355423784c626520dbc0d1133609bc31780b11346265c0ca899504c622ec0e485bf133e066641c87a5012a2682068c0251346265c4c888770b86034439d81b703321f3c45089a10bd2161426a8b0f0c22265c4c8873b0cd2170c3718985091906660db899701a200943528997132221dc2f78279132e1cec2e18c5303321d643d588fd120a240411b820b1791044e59f811317cd09463418445163222fa123c94b166108f638286e50dc218b20dbc9971322034439d85c3004a21dc31789a30bde16442f4858b0b0a268417187cf113e228426a89a5161e18441ab8549011218041288247047a094c3eb8a7513260f4407981b713290b8e4cb80251322034443b873b0b8617a44d0862f04f22a9c2a487ab11fa1efc17181fd069a2d1a171c9971322034439d85c3004a21dc2f482790c5e2a9c1bd8993017617bc2c589a10c6e2654171899e8c6f265c4d186310d4a09e4553854906ae268439d85c310ee1ba430089630d4a2a9c4c980bb0f560f444d085df132a1c9414787f70c7e1de44cf82210c6e2b8231fc405080611145f1822712ca2a2a2f1cac304390dee4cb899110ee17bc3128627132e1a9439d85c30f560dec47e88870bc518c64a18a0e8c0313c44a58b308bc724144808236832f1f143fb8220832b152430d89431349063e4cb8943031e19b40ca81970ab516fe4d2894316f9159e4b189570dd113360448c2a8927265c2e1863f0c8208da171c83915da025211bca3b132d07de0b7823705c503464ca862f004a365c4d18beb132e034458a8329157a2dcc5fa8c2f0f9e266c44f89a50a920d5c0fb8a55186e0cac6008d8703c226442e188771a3a2f241ee849317922e744de829916ea2fe458a8329157a2dcc5fa85b118762c044dd85d5113e379438987170e3a0d9c4c885c310ee36e449f89a7188e267c66684d519b216145d88c390e4e260c2df85310dae2dc426086050dba1cc459582ab16f225fc3a24493932602ec147891f16fe1354615808915ce267a068c0250f5609e447e89a31342266c4ca816f132e26442e188770c5e2f240688bc912022414498899b132e26442e18877110e21fc4cf86cf09261ab420988391716025444c89b1017e2bb44a8845f099a1ca2249c997133624c44828901179221fc367872d132e266c498890512022f2443f86cf12d62f244438901120a24c44cd816f132e26442e189630dce2d1c4d28bc910fe221c4c88877127e240448289310f56170c51c83b1017a2a2c5658b8b08b6204c2f185670efe18c411084cd0c02124a396c6e912d503464c980bb051e1cb45d98617123e26944cf883901a202523a2cb771a2e0a1c694875d0f062ef2396c99b0a9226944b547299572247a374c9a506ae2c42373c61704be06d404c85910d96275c49e89470ab11b3e2a486cf13491b4638286fc8d9f250c59d83af171612ba32acc411325159e48085668c6326442e186cb0a621d142b3c7bf1362251c40844dd9b5236ac260846d08d6159a263c9a109ba131c55f83a48c5f316c01245bb95160802153c2a7132513d65e5899289a3157c2564429906212b2196c03716a90c960b6820085b70a5407942d5934a07f42a48b10854f021c14a87a6849b23f442b893118a9043e10582130c021c3a030c97d1b0e362a012c9a3132e25ac4cf810f132200941de8039187e12344d04025933e2684246810f132200e461f886d10ae00944cb86a500c2))) (q (ReplayFast.packedGroup 6 0x81410388891352033c4bd83e501aa0314255899e85570ec45ee40ef8192266c2a4899502de03bc14481fd08ba26d44cb80991322170c43583b10736117c01e8313091a2682077c99704f200944ca80c901de2684246899b0a9205bc1308a631322170c1558993051e149412e891f04e21ab41028207135218844bd888907ca033c06a80c50956267a155c991105a21ac2e189a312c21744300865f0d4e25dc316827b052614f414ec91f07d103be01289910192266c05e80bf105a268454580bb13260ec41d5839b0c020c6c4cf822906421342064c9a3004a03bc0648039132a00943468993110a267c42d886d0b9630fa077c9a512aa227c30f8943132d03264d1802501de00944c889a30192265c44f8955128624e435c86b70bd50326064899681df26944aa889f0c3e250c4cb40c99322170c14e899b03fa0094528899310d626540b7899f0956034406480251322267c4ca89cf14a20a741558654819311744ef892d01de02cc138803d10ae1ed44d0848d15622c0c06442ab933600944c88a51132626540b7899f01a20a740fe886b0166215c3da89a115621e6410d84c717c90a764d18025053a227c5318996853b26944ca829d0d1a00944c98039133e221442d886d187e12344d0429d997230bc5ce89bd05321c4c5ba829d16e62fec38b8aff0e46300460788cf18762c043a68b15065230e41878c370656330466d872715d62dc439880250ba612c44cb8beb0baa1b5c36e82ab0bb22ddc68b874f1bca35142e98db9093e344c6958d3d154615a41848a7f1a7234243b944b1997230bc5ce89bd05321c4c5ba829d16e62fec38b8aff0e46300460788cf18762c043a68b15065230e41878c370656330466d872715d62dc43988995133600945d889a50ba609e4086853711f22ddc68b874f132e266c4c88a511326267c1a28ccd165a2c546f289a51802351465c81e1185e365c2e98db90baa1b3c292826b17d61b5c36e82ab093e344c6958d3d154615a44d08d870e7e36844be876d1b1615dc53f847b1a720d443ba82a316822cfc25881150dda132c52646cf932220b4528899310d6268c4b0899b1536261c42b87b3104e2dba336c8851791190658c81bf043918de43b89050c6d133e26786d48c7f266c14581fd0c2d18de3a5864a8c63219c3d5885e8b7f266c2a485be8c5f042407e460190d62e4a101c73f1b1636846ce8db11b5a15bc10145dd8782132a2e5c48d134116fe0fe8b2e898f0d741af8a5f1342123426380b7180e267a1f5cb8507d616ba2ddc1a7138606922cec0990fad164614e8b728adb2af45b9456399da2dda2b0c75718a5153e149864289b30f244e544918f2a0692091c5490245122e4d2828d154d105e3e783f5154d0f0e1ee823e877f09bc0bb8b648773175461042e7932a2ec40f082e6871309bc0b7851b08910e06246826f189a2d944d442fb8a7a14c2174c2cf17c10096012899e8407130c2b6847b0bba0d4425882a2804b0094253899483eb0f6c62441b780720f0c2488c3e81c303844d0412d825a28ba048c1a313ae0242070c43313ce10b2068c0b716d100964cb89a3036e00944d2889f154d00960fa89a3004a06dc07080d10c5e265c4cf8357132a145c4d089cf071230d417487cf113e080a174c27905f6177a13ac13f033d083e11b84450a45080e5f2820283eb265c0db86a50c5e034407089a306ae2684117896b132a07d410789930f9e0f445a58275133e03de4c980a7095612644e78919055a03dc149834684eb265c0fa80e10c5e0d5c4d181b701a226844b5820f0f9e2d2c4508995045e11144cf8993014e12ac24c891912f20224348422f891613fc117420f83ea26544cf8279004a0384068862f0f5606dc47e89310bbe2d344d1899712d626842558499139e09d44c980a707a20d5c50c820f044e020c12889cb0552309c282822f123109d613a82ec84ef0a3c134422f877e09dc2a7420f880a16420fac9951346265c4b5802501c2034431783570f5609e40db86a513421d5c11b820f0f9e228426a8b4b088a1e841a3879f11ee29cc4cf893104460d5c3d583cf095612644e781990ace09a40da828103ea069c4a9803b02760bf413e821b0b3a246c0cb800516a1083e4cb81b70eae1a944d18237132a09e401280e101a218bc1ab87ab1342177c47e844504a224c448289010efa0aa44cf83cf045e26544d18025036e265c11b82790bbe267c4e7862f079e0944154896b01c203441ab89a1080a0e04068862f036e265c11b8279004a177c2228001134603841ab87ab1342101450c899f079e094415488fd120224144ca850512c613641dc80ab093212ac1e78931169a09bc1078269005a06d4140821b034e254c48d8417063e2d441748385177d0e06374837700aa1642117c381139e12642558b4d132e25ac35283570f5602c413781990e3e09a427881b50502069c566813f045e13e444c8867110e21821c0c5bb12c6254451b895f0ac20ddc1c080890dfe1c0444c8563107e20622ddc3cf0772268a2c8ca8b03f61e921dcc2a90eae1a94433886110fe1d4c443889913621bec37e8947011222e41dc45238d4a1c6a1d7c16d0f310e261e78517064e0c0c17e8085162605b42c8437b934204140838ba107910d3648c82ac81c309e44cb802501a206dc317834d1346227c4d28549132a) (q (ReplayFast.packedGroup 6 0xd261a483688e37266c194884d11762c52042c51701091c4e52a8c028e032d045638b3e8dff264443b8585019109de137816f04ed1bee11c85728df333bc2e746e586ae1b92376c99b02de2662072c039077a0392373c6a515c91b9628984ee8dc3265c5f585d5182d1966238865886df12dc1b787808dbb020c07d436586ca2682367c5d917e51b2e6958d3c8d7300fc2974675929a2a92339c88510b5199656b83128cb3267c05784a71329004e009800f1401195e00b8013158119261028013161504b63a087c6824f049c09643678e3a0d9a320caff06cd188638e872288f72bfc391435188f60d421a4c47b069118565b887308bb32dc468b45cf96e23452172c2e516e90a6614c8b748b7f30f4580459b979e2dca2ccc51f1346258a2c4c4ff17b1158644289688a4b1c6c4cd45238a46266a27ccc531335134e629899a816b02d44c9424f849e266a268cc531335131e3ef8b96896316244c8446796fa269222ccb7f132110060fe8b28873b267c1ee888513e6134a1bdc3f302e611fc49a434d8ac2266a195c7e5188d0c962028324845f14d4117431b8b6e29d2014c0a300510be6365899085c311644d142dd827e0b7216cc04d05b105ee15482e081a305ec068420f8066040c0ee803f00c507de2328467079103be26a8640815f265c4cf8995093212ac4e789a305f2227c4d289a11142228c3e780af01de316c0fb802504f21a94107822f0cda264c05383d506560c6c22284d504b223dc111893106f60f940b6813b034e03640da834c86f7264c1ea80d501ed083e05786a5133e265424c84ab139e268c17c889f134a268445088a30f9e03bc62d81f7004a09e42a48535041e264c05383d506560c6c222897511ee0a4c49882ad06cb0414083891906f62b3423280e08637049c18d432b8f5e0c6c58c42f984f200944d180af01de177c17c832b0d62265a195c279004a268c05780ef0bbe1a1417c8997063728f42e742f98d061a1432042c1970636aa020c04102220ab20fbc0ef015e268c01282790f56265c4c888770e76170c064858503ee29a43208ba8857f0afc33242ab87920ab212cc09904de199a077c99f1342123412c80ef007230fc43683bd10ad03be12c8995133e03bc4d188a10f9e02bc012899116d60bb44cb89910b861cec4d0848d134609e44b086a5105a261444484450e061ccc333886b0dc205bc33a82c084b303bc4d18025132e228c2d08ab2849b080411ec2f9047905860b8816d043503be0778039133e05841de8c3f091a26820b0c0af133e03bc01c8995004a09e40b089a1091a30fc436885b0f621ecc4cb8b0f134625842d087ad15662dbc568881d027e0964538816f18c5058613c824c81df265c057827902c223cc4cf80ef11fa24c44ca802505da26445a689a1134609e44b0882d088a1e3c486866f0cba21ac16040c585560312160c9910e76170c0e4833d0bd22d8c01e822104562c9c1c1423d82e225ea0e4c1c9132105864cb816101dd08361608da882d3264c53d8b6682c32644057873b0b86268c0128279109e1ec43d983e90bd22c3c01e816105ae16642cd86570cb224440b484450b4105a647d85cb0e660b7c4a4890f041a29240b484f9047903be4c880af004a2dac1ce89970f661ec44c8886b04f2170c39d80c90bde2c3c01e816105ae166c48885cb01de0c6c22285a0863723ec399820d121e252411e868881df1ecc3d88b0f13462924077869115661eb40b28ad081df2094077420186ca080217dc6a50e6508061f28a8b0649072643c83168333308436d418f9a562252077c8290ce5033e3bd88168193287c4c840c593a60e0a057c025015e2a644cb40af818a009405789950d1a264c4cd816f0192152463080b1117607240cc899e8193219c442885a815f268c01280cf004a265406280c904f202bc2df8c5a815f266c0fe8289132221dc0b789a3132629442a489b508ba265c04c80bd017e24fc05789a1151608041f280ef031e227c5a3418f9322265c2e18a5113460bec4aa86ab031d0bee28b82d481df170c43b881a819f26944aa889f134a265c32486aa8193009418d89a3004a03144c8887713362654064854901de265c2e180cf051e02ec48f82fa86372a644cb42fb932220b45bf84d483ef264441685e90b0a1352067c9910f9e265c2e1899b10ee05bc4c98a75127e13541118585133e117c04c81f713260a4c44280ce83ef26d4102854110720f945f240ef93360324062899502de009413c899701de09e44cd80bb02de1524147825d1322265c48f86ad063503be4c885c3132629d42e889a312c221dc4cd893f01de0a4c11e81f70c82088c2c2899f08be02644d089b510720252077c99110ee264c49f85c314ea17444d1896112ee033c32f865d11162204320858508be24bc17d874b01dd0c6e4c889970b86268c4b08877105a1b2c2f485850c82197c546862d16da267c29e8a6515c107de32f86a70df103be3c684db0ce5033e4c985d112c225dc30a865d0a7a0f8c3c6882e8193316c062c9a3018a269444f802512aa265c4a1861e818b03244cd899502de1524062826f016200e4630840103ee2682062c991134603bc4cb85c31342123444f87cf0192266c2a4899502de03140778997004a268c45189910b8629d430040c593260a3c05d852504ba247c13082710d5a) (ReplayFast.packedGroup 6 0x1ef43e18ce304fa01344cf8499095607ac19383470f4a09da193c995019a265c2ea8c01173a26f414c8beb17f2303c612800b0e32078459682390da62f345fa8a550b7e0d9c666872f095612646f28163134202bc3f38ba31b7209e41498bb718721b5c36d89bb19b233bc30a832709fe34241b2898115c21c7c1a84327891e1a2c09d8373084a19d20b1c99502c6129c4cf40958fd61fa4222809482c7264c4cb8d87134202bc5d18d9702c602bc3ec899300f2268a0b1c1c7189a0bcc01c827900361d5c4ca80cd132e1a944d080af0fc21f94222879f0f420d1c5ac81630701071e65c899503c22e7459582390da62f3460089bd05322fec60788cf17d62fd452a85bf0e9a002c38b8621007209e400d89930eae1a942ea8db91a8a1f8c3ec87e10fca379468e84450e661e844ea81db18721b5c36d8cc115d6336c3938615133e1b8425581b7187e17743674079819a02bc3f38ba30f5609e400d86a5003a26841a5822f0eae26543f087e5088a177c539879f0f420fec1a384d50f4603541118581133e126425583cf05fa15042b38269032e071c14080050cc6254c472821b064e01e200ec7eb0fd2111400e434b8eae1f843f28a4f0e461eac22285df10b21dd426a887f120a24042c0899711321a9439987351362251c4a886fd032e22c442040af932a02bc253899e86131d8c4cb416384de310c103852d02c5059e4c888770f3103364cb80cd132e26944a182790036265424e89a3134a1afc4ab86468037265400d84a7133d050e4c88b17069503364d28a990fc6009200dc99b069e006c2a481668037006c4d04095925623ca00ec92b0bbd006e00e8db9069e02bc3f38c2f132a07845ce8c650da62f3460089bd05322fec60788cf18ae265c5f58bf514aa300c4dd800b0e2e0d9c066899b02de1f8c3ec8de51a3a267c24c84ab199a336439389830c2a025400d8991132a03341a780af003a267c6668c2f132e07845ce8c650da62f345f58bf514aa300c60089bd05322fec60788cf18ae26ec66c89831346361c3d5800b0e2e0d9c39386150b861f6468e87e31bca293c3f28db90baa266c0b783450286319461c414386a21c742ec8d290eba1e0c1b088f309aa1a1c2eb8bb10e85025665c848d19821b842ec8d290eba1e0c04a8c65187102561a8849f050e0dc42b4830914fe3514429814307f624b42788b4b09fe2a5200dc995069e267c04a40198036006200ec9950942267a00cc019003a1122236ccef0c290d3e4d287e3015d0a7636c8265966a17544cb40af974602ba0e7c9a507ea144c21b40cd819a266c32c87e3134a15240668167932a059c253899e82cf361c4d08d45185e265c2ea8c01173a26f414c8beb17f2303c6128c57132a07845d88bb9179a2fd452a8c03137619643f189a518ca30e41a88cc315d6002c38c836719b61c9c30a8de50fb234742388db90dc230bc4cb8beb03c22e744de8bb117722f345fa8a5518061754600829917f2303c6128c571376333466c89831b2e268c2ec86cf1a5236a46d5875d0f06238c236870d1546282c39f897d1b1629fc69c8d251a123442066c995019a129c4cf40cd8f8a09944298c2f132a07845ce871b0da62f3460089bd05322fec60788cf18ae30e456f8c0313760d446618aeb00161c5c1b38cdb0e4e18544cb85d517d62ec43f18de50fb234745278ba31b7226846c3848d019a26442e1899f068a333437085d91a521d743c18361039e0d143f18de5134a1f6468e8a4f1b72266c0b781670e8602642eb41cf99721b7c0e74167949e1eec2f481670f7d073e4c885c3162a365c4d18c2f13361dbc143837106121cfc6d0876d0ec236c46d48dab11c2238c23681cf14160db41a78b2d165614f405d828f05391efe3e188fc8e87365c4d1899b02de30bc0f08b9d13261d0c411876f050e0dc439f8da10eda1d846d884dd0982077401b859d0f950996617899503c22e7438d86d3179a30044de829917f6303c4678c570f8a30e456f8c0313760d446618aeb00161c5c1b38cdb0e4e18544cb8beb17622e8c6dc82648baf266c06887a513bd09966a28d97134617543f18de5134a1f6468e8995133605bc61781e118022e744d08d87133e0d1404a8991162a170c66686e119aa17642eb8d291b5236ac3ae878311c2238c3868aa3039e0c2453f8287093e2de45968b2b0a7a034414782f90f4a099204ac9cf091a266c1df87bf040e109404a47c59746265405784a7133d03364cd816f01991efe619899a8e37266c11c871b051e2caa3ddca4f173e092a3d3c9910132170c31e448f891e23ca1fbc5470fc6269204ac3f7012907ae4c983db06d2041c0828919159a07aa3d2c205040e109404a4687813209bc343845885fb0bf45f2479b9336081c05986168f331164125478185ee2eaa3bfc05506ed0fae699839107d51dee5fa8a548ef302d410d46e1933e33341a28c5e86a3300437042a386a20a8a3bac7ab11ed1a9e39d873281f701f407d418f9a22063a217c54104ed02364d0813d085e02340d246878b862642327c9970e061a9c32786868ec7170c39d89848e97252c4a189fa8227044c5a047458db61752398c5bf06cd1cb669c837084ef029413b472993763362392cd3b06e11c8e44380088e3f0294616471d999a267c6618cd5068a311236ec6d507710da64c980a10db9))))) (q (q (q (ReplayFast.packedGroup 6 0x51410f430982fe086a171c281107509d613a82ee82d326943598412812b26943598943012903564c9816901a90af628e82cf15e509d633e8275134a0b8c15e889f0aa10af64c983db00960af44d142e384ea269435f87570e661ce44cb42dd934a1acc55542ab94fe305469c427584ea0bba09cc1390282195a037c06f086109d633e82750a8e265c39c86670d490a8610f838300860cea13ac27507fa268213ac9970942268413a86a50e72061c5d3427588ea2812124c3c5178108be03e8bb68417118425e420383c22f32036c9a30a2601b2086c99300960a5408641eb8ba20f8c3c68961105d07362bf821c838f143c4d7411f823e018a009c3dd0942268c00982bc8377143c1ec408f8e722c3c3334013934601240218513059e004c036808f074a15820dbc4830b1d069e36988ff0b35067e4c98069055506764d185130025059e4c9810115b102764d1814708aa0a8204bc097013a0cd2086c99307b613d207bcd1d050e1e0c53f8371040503c60218343140d03161e783b4815f2fac5fa86dd132d025630e8a590c35023612d866680671cec333401b8036265a016cc3915bd007661085be803700b40788853003a09e400d86a5005a03c40ce89950fca293c2228ab3133e129c4d188a30b962b4409f809501e21f94016808d156626544cf84a7134609e400d819d088a1a944518ad1027e00740198d8713421eac2e58d970fb21f9c3da810d036e071c01c85a304b20f6c19f8321067a2f6c0cf40959322032439d803d14e205bc12181a0811b11c400e403381e21f8c4d2402d932e023400e8033005a267c1768279003603c462689910e76170c52781cc811b12344d0402d84f2006c4ca899f094203dc00e80330a921a9407887e7005a0f3c4e784a104f207040b8817502da23cc3e782fd0a4a1de2016c02d126223f40dd80ae805b09e400d8995133e129c4d184a101e20234019899f079e09e400d8995094e268c25089a1003a03dc2a485350d4a29a40788499139e1f9c086809511e629cc3e782fd0a4a264c1b2836915c20a4c0da864313aa02640168249034d0256342824a806717546008b9d137a0a645f58bf9181e3094005871904f2006c07b8995133e128425380f1012a37946dc81e11a8a1f644d08ccd006632e41a286210e5e03140b78c2d0392315c3698c390e9a2f3456f835119b2300c4c1861505c50316019899504f2006c00e80f1133e12843f087e5149e031425389a314d2092c22288f7126221641ee86a5139e059c4ca899f0942007407b8279003603c43f087e5088a23dc4988a4f094e21641ee8d87134203143528d97012a12643f3810d036e09640e3803906ca082c61f81a30eae093c1e08ae5158a14140f541679322032439d83090d4e15f401e866705261d5c382824304b6001452581a28067265413c801b003a03dc07887e7133e128404a8de517d61f843f28a4f018a129c4d18a6904961f6468e89a11b0e333422288f7126221641ee82231a8a17546008b9d137a0a645fc8c0f184a002c38c8d971b72273c0f0808d0696264c59682390da62f345fa8a550b7e0d9c1178c0304ea26ec0e0816d13e233645db81670e4e260c03e808306a2185410d871d17ca1b3c18f8033041909d64ca82790036267c25080f1094e268c1a58a4f10b20f743f087e5088a23dc498808d0d4a09644d0820a806700cc0818062845f264c24c810d185a282429b836514f1082e3d18993139e00e45b281a3036a2edc03e8083070611242128bee83d700e4246816f0486096c27985890782039a0e4c23906522cb41a68b1682cf08e461c416387ba216207bc0f10fc62692078c6590039033627681f0803b007424689a0815f1f942228774803b03340578853003902364c885c30e7629a40b3401d933e09e400d80af019a00744ca89cf174602344cb40c58fc21f9422283fa811b0f3c4c8873b0d4a0bb43f087e5149e111406488f707f61a9c333803d0f860a4c3ab816f011a031418b40cd932e03dc3d58995133e273c3da80af0fb209e400d80cd003a26443f087e5088a1ecc35d84a7134613545598ad1027e058c4c983db181212ac52787e70e76170c0648a71039200f40b7833f064230fc57481a101e22f6a0b1c6bb0eae1a9c4cb40f7934226544cf84a7134609e400d80af0fc22e8c3f284450fb200744c88a4f019a1f9c42c88f307f629a426a8223132e1a942f786a70e76170c184820b0eae1d6433387030e1e1e944478aa106ea252c16e855881ab044410f401d819a02bc3f38279003626544cb86a502c6007401c899f094e273c25581b7187e268c3ec87e10fca0f0422283db01aa1ed43d98ab30b46302426a865f04b20c8407b8b0881ab267c0b180af019a1f9c00e87d907b600e461f83bd1a8a09e400d87e517461f8422283c10fc626542538345036e12ac24c89cf132e1a941fd80d506ca096456281a302de1e841278369064d03de5ed827480f300e41de80e6803b265400e84a7133d007613c801b015e1f945d187e1088a265406689970d4a07ac3ec816307a2268411787ab07f61f9c00e80d5134601e407b899e83d726540f584a7133d07ae6a28ba30f5609e400d80af13460d2c11f83dd04f2006c05787e517461f842228995019a265c35285df1346096426a82230fce00743d583fb01aa23dc3ec81631342) (q (ReplayFast.packedGroup 6 0x3e0078138806700cc4cd41b785de06da078c0f1133d039607289908c231b944d245e78eae1b9a0dfc7db037d17363ee8a148b3f003c32b45978bce266a158c2eb056115ae1af82070152246a1e0c7f907810fee14983fa869f0f741a743059486266a181c303111905fe182817e8acb1f7c5d445018fbe1732263c00f0c9109fe4cd81fd04fd112e55789a4874700e43cb42fd92261fca0bdc17b13220bf44cd885307461ecc3d88c51133e1aec4c98995132e171401984d305962d342cf85f082f70bf44cd89910896213c42985650f661ec462886bb132617c41148ab30ad6184426389970f621ecc4cd86bb0f56264439d80c90066134c133803d05ae23a447586eb0dde165c337862d0a0205ea32cca7b043d16e61338b308acb0eac4cf8017002a159415a89a085fb267c2dc8ab3045212b417e82b5134116e605d89931322214c18d899688971ecc3d8844b133619f42dc444b90a6112c3d987b10cb21a2c4c9899f0756265c3548ab3045212b433689a0811f266c33e808e8d1702ec4cd867d011e265a33ac08f133519b6164855e8cb31ec43d9866d017e02f432c83f91341196605e80bf0cb2214c33a89a312ad19d63d887b30f9e2684545864515aa265a336c99b0cfa023c4cb465b933e0ba416783388cb3269432c899b017e02f454589a08cb31ec43d9867d0cb2023c4cb4659934a02fc05e8a8b1341112e225899b0f661ec433e808f132d0cde1c183368b73266c52186bb0e8229cc4c8456b8b722aca19bc99f066e273c19c444b816226442e18996888f268c22589ef088d0fce1fe880e823b2654147856a822f297408e81170a5d0c7e4c983d50096274a13ac3f30a960c0413a42258fb219b2033c4df03a6010c18f405d80ce017411245e78aae28fc1a345df8bbe23da2e2c99f094e012c2f48ad28b830f741e785e685630b2c158442b8f9e227c2154535934a0d5c16a451f85de267a273c8990d4a1f0226bc67d1191132600b8011074a145c1bb444187ba0f4442c443d85260a3c4cd86bf068d10ae56d8440865b0d0c19643c18d8625c204bc99f012e0cf42d1437d93460f0410f40f79a3a1e0c5518d991346361c39f8da113421db424080f686170ee4601430993420ad418541838b8a18f2070cd3b14fd022e14a8166808b264c501821b008a03f2009c9970026267a039c9950f2a087c0a389ea802726543f1808b0026151c4cd86b30a8a250c039408b80261514494808b0f6a2152045c921124e24a4184801301160df427284d70a8e266c2a2842b132605fc1ed8183141e0382215c99b0d662154478824e8613004c2a3899b0d6615143f7894312b201ce49c88ed10a9004e2a3899b002601cc4aa889f151d01d617f830880e7004c53189a300e6004c1ee88851326012c2a3807502e6022c4cd86b306fa10ac03982b900261fbc4918821161910ae24182ef087a24dc18680990e72268429a8b651405004e1ee817301160df427284d7143a10ac17780130fc625aa215c9930052060c3f1896b01c32a1c1bb408b80e6264403ac2b90fc61fc2039c99f00e621ac4c882ef0ff501ce3f1854510ae151c4cd86b30cea28742a38545133e215c2e089a100ea264426480e108fe10ac045865910b6266c359837d09ca135c273807306fa267c0bf818280e705fc501821b044e196c03985c50c32250c0cd84450d8101ce03983dd13361acc32d85c5128620544768939103e026c28f4675932623c4127407593361acc478803280e701d4039451f9436147a32ccabf1341060e04181828a3f232c4c940fb9326040407d42c7934607640ee8795058e147a0c1c1830435191e4cd87350ea219a230ec75712ed0df61be82b513410df6272837d133d183e4cf8279053e0cbc2f4ca0d066110ee21d85df94ae23d22b2c42517c90df6208856480cb026413785e880b3019402c837c8bbb2acc58e4521933609bc29045d7843610942e5c9b7153916262b8899517622ee4101457f97ea3044467457d8f5626fa2b0c9910b8621ac1f4454f8b0e08722a6c3cf059e2bc229ac9910072017c3ea45258a5e268228fc87509650ee6194857117722f345fb86c90772265a285c56f0de513ee2228a4289eb26943f1861a897b264c1ea80bb15cd0fae1f58d30805b00b42df44bb8d9a1d1224dc99302022f4a160c2c11b510b6e4c9808105b5123e4c98b2d12ce16ca230c6a50f410fee044860f01e50f8e4d286bf13a10f663eb89c116790d464d287ef0a990ab64d183f9096509d623f849a811b0bbc1a88997011a1f3c0b4408d86a226944cb808d0fc60252046c351134a265c4a186b30e72268413a84a1134605cc04689a306a226944cb86b30e7226842508809055a265c52d42ad9326012c3e983db176e02243f182dd106a147c04e82ad014a029c28584fa811b11f433e8475175a02342a583f70c3a090c5c6851f16d6215c11f809d132221b41ee85a3070625bc5738a5a855b264c4d189d3055a040c1e483c18a5e0b1422543b5879e010c02482d110e90d461a889970d490e06433850310ad03be1e280ee86eb1f645c8437393260f2410f807509750d964c9804b14f2153c15643518cfa265c39c83510a8e199a1a8c9a107fa203a1a7c2a9065d0bee3ab82fa8697012410d43358a7a289a17ec35505f90c9e25c873686430f741ea823e863f) (ReplayFast.packedGroup 6 0x1c6438b85d517da2fe20f6c1f303da07bc62c46cd813209bc333425f98c21e9c12f4135829a04d2132c6cd04c91d4639c8bac85b7264c1ea82da8e6b1f2c4cf42db9326012c16d46938ea2139a32ac68707910f1e4c9804b0ca90e8e04c813f0d260e8a145c7cf113e0f1a0b3c993014a0a2c0b346df9736269235ac6a50e6a1ad22b1c9a5051a104a251c563199a1b7a14bc29703750c1e25183068baf129c15d4031843600c42eb481b933619f440d48238d8624ca410c99b0d76093a40fc2f70a8a11d240ec2ef030e0f7a40dca7d133519ae4d2816914b22d4a298c66b0a61206613c804d05750d1e3fc8346902723b442b48119a6220fc6994809934a1f7416e47fb999a267c39783448577267c1e782ba88f305cc23c847f13410b2e4cf83d505951f161948b1504721f1459546b98afe315a22acbeb0afd0a0e4c9845308aa0f241e880fd138e1ae20dec28303791fe605889a08fef1a1451741bb895606ea0a2c14513291fce00b8011134a102c1d644478f1e2c8a162c9a3058a114c22347f1865621ac2ee47278e4e333466c47df8aca03ba3edc87f09cd1f2e02584a1065d13261ed8087059213222b9c3290ae5036e06d80fc8f8f012c1ea8bb68f8b040403e80fe8f7b07f433447bb8fb2299a377cbb91799068662b85bf0dde30b2011c99f0042008c0d0478d8fce0d5c42b45e181ce17242f046ed83fa1bb21eccb9913210af6073805f07b1060e4ec818301d108064cb86b3057a0802395c99b0eae19a20cec9a3094e067235ecc0f184904763c68a3080e7047403946b58ea21cca34fc3c1132506861e781a083ab02c44d0414182820752331c86b0c8b170c2f945b78f6a1b721e0c73b077216dc1e0460f90da1f8c42d4551944a183a150c23f10d61ecc125885a848b1f9c55a42178fc621ac42d41d38b32055410b82448187030c1504145828a07640e944f18fca24ca1e3c3c7134911be05889a083af010c0ee81d6876300dc0ee81a2866f19144d242cb933e0b2c569425784ae2652152c7410cfa1cca12dca61088a1a9a12bc4a70549094e3e7846f16b9090642c8a5310ad02c605886a5132d06864cf82ed066d02c612080bf034202f454580b104022692120c241132602dc0d080b315160fe44d187cf0aa109060d08241134a100c202852d02ae265a120c1a10f9e265c10080ad01522a2c0b44201932e1f8c4a185b883430904129825704b608043da83b11326029405d899713221cec4358a31024e170c42b80c90fce1f8401e84f112961a940d043b1933e095c12082010762198c4c880a9084a2d944cb8a5a8cc71ed44cb873b16d6049c3f0844505f50ec61d882008c93264c01f8b428abf2424395447d887e27a21efc47d094211d2123c3df0c9108064cb825704b61eec4c882530f7a09041008993132a1cec43585c304ce1a940648561016602dc4cf803d0b8621ac3b786dd04522d644d185830496091c4b58a6a834318f409f88bd091a0682214c4d515a10ebe5598a2e857f11f45d1847484031ef412987c5017e10a44ca83af095a2654100869f0abd0ace15982be88531f1412d87bd0f76264412989970e76198c2cc85670dd2268c564871b12521ad434286830d7a10a2331c7bb1322096c4cb873b0b86095c12982410f8e04ec3318155048a1ad44d187d514d6252c2ac886b0f951f1e3de87c5017a02fc3e347d58e760ee43f4896a8d6b1ad44ca47cb88be1a5c4d647c78ede267a3e2c7bb132e055e4c8886b0e76032417d832b02ae1efe34185dc8897269444f844a8f7b1eec4c889a50f7a2b244358257048212340d0803d0192265a3dec9a50fc61ef44c989950dba268c04a89968f7b1eec3de417b82f621823dec991134a04b2257c913095d1eee3dd8997134a1f8c04a80c713451eee4cf80ad01521eec0528993132e296a3ddc3bf0edd1e960db89948f471ecc13e44e9933619f427447999186268a3c6c7b50db91dee139826887330e6443688568dab2fac4cb86d50393072461c418b84720ca4595818b16291de628188588eeb029c42a476f9516086c1d28763856a2f923b0c13f0ca22d5a3a2c9a107ea2114218461d8c3a2e944bb46618ca619823a1c9e5133d06fe45081be8e571eac39145cb85320b942b88c65175d00be056802f0b95074e4ca81d3139e075233ac7b10f6619d2391c67d0bbd1c7e38e8ccd0e551c7662d8ccd19722c6a38dc6bf14ed1bce3d887b317d1178602f85e10f9907de0fb89188ddf07f4375c99717d61dea373c9971286170c34446318fb218c2372c2050cc5163e01f80fc85ff0bfc2c7464d83b204f40d544238c9a108c5c046dd933e0f6c1678ad28db7365c45a8d988db3262410f464592aa112c52086448daf022413d409b85260a3c2cb40599326145c0438295013603d402c821e8d9f18cc16045b9932221ac39d85c30b7217ba1efc3df0079071e28281c68d17145c2aa4687827a07642dd466f934a26ac553466d8cce19a44ca8293009605d4152465781321cec12f42e585ca2f0c14c89bd173a27dc5e242d7807a0b5a033c067132911863ab84608a9f140c2a744bb8976265a06ac62901a918063ec86008c932bdc4c843b98d7e2a5a1a9c3530771172e00885ca86170d4c18544fb89f6266a316c8670d0d0af62a48bd08117022c4c94139894e0af203cc0791321))) (q (ReplayFast.packedGroup 6 0x17de4ca804b051e01a225bc1e11799018625b80611341176643f886510c1173e0f08c1c8717267c1678b24870b1e541c2838b158907d628982cf03e9072e3a081ca8b9715cc60e44318a8a08fa169c04b05a510b62188a05085916fe605801c8b7320b44d142398472166c5d886fa8b131c5435c4587801611f438b86bd107d097e12f89968307060c4cb4189906206222b8ccf10b9d15b667885d88a6333c430a44e999de1762271c9bb0e4d135e4dd8cda89771d34393429985322fe223ec29917f5002e14c800a88f7263c5fb432986521b4a22ac3290ae108e611c86d288471adc211443d837e1f5212dc6a504b510be36c899e857727b44cf82bb029a07ea1efc2ef07bd10462dc8996880310943b7435386a612ea1f1c7e312d50c6e3e38992861f1bb44cd42eb85d61d8a178c3bd0c1d09161ab824485cb227c5074277880a1b92017c2f1005d07e61f189a4826b05b409a41f38ea2266a071c0e3132107be57d89a4837f1fac41141a18a622642057c7a9037d003e0c0800e80a30c94362402d805a014458b83290ae20a642b68827187211ec057873080a3296c0168b17065215c414c85890342014423d41a1805a2c5c194857105321624413873100a202ba0c5c8850fda2182016c1f3005a26940d0854703de062c52d41ef93262cb420082390ae20a644ca858903de09dc5fd8455061d062e01689a503e606840fc899f0ff20b9459582390a8e062c0fe879113290b960be854700521e94208842f132907e65ce89bd053206840f9802d134a264c5968401047230040f7856d104a1bac39841a183e600b40d38cb9132a07e418d87ab134a15245d882e503421fd44d241a1980207bc21e8bb105ca07bc60089a50a9219f426b855f0c421f3c4d18589104a0d9c0d08610887b164413b8825061d0c6e4ca831b034e32e443787ab10ae1cec17d86830d0a092a18dcb2d04720c6c086899e86372ec4172858917f6209c35e86eb0e610c3e0d0836683f3069c4ca8cb913262cac11c87ab133e062c0fc84d70abe1f3c2fb41f98ae20a642b68827187211ec0578730831715c414c8c0103de296c2c48c39104a062a0f9c6a509d207220cfc5450f01062e187873080a32ec44ca8993165a259c5b0402d97620b9402881ef03162ec4172805103de30040cf802d11de18842c488250dd61cc20c5cc2f0c82315c35e8beb17f10146016889f0f9e26542fb899e805b2ec4172802d185e062c016819f185e2ec41728051165608e42c4882717f6190462b8beb0afd062e0f7864118ae1af45f58bf880a3266c4ca8289030e30bc5d882e503e602943208beb18ae2fe42bf8589133e0bbc028402d833e00b44ca808d133d00b60cf8bb105ca26540d38cb90b220724413831b005a2ec4172859117f6209c0c585910dd60c6c0e481a719721a14341859103f226543fa816883f310f458b8329187202ba0c5c73117d615fa016c02d08fa1cc427182390652062c5968b2b162e1cec41a86190afa0ef417b854b0b9607e2271cc39015d11f62c88bb105ca11ec3108c38833f2ec4172819f162e0ca42c4882709c62ec4172819f162e0ca42c488270b0e11f45d8819f162e26542df896716c22cb452d45bf88fa19f439c89930e35161e23d8367015e16fa271cc3908f60d9c05785be832b26ac0ca447d97620b940cf8b17065216245fd8827185e190462b8beb0afd067e0cf81c9132a067c137816f063626845648b56805b2ec4172859117f6209c60086bd0c4200b41b341c997620b942c88827185a190462b81c908f510f63d5847c86372ec4172859117f6209c617864118ae2fac2bf419f97620b940cf867d185e138c0d38cb9033e19f418d87ab0d0219e43a3858d0879138e59582390b12209c5fd864118ae2fac2bf443d90de10fc43086050cc50c6e6178bb105ca2cb40f982390c82162462b8bfb17d615fa0cfcbb105ca067c617883b034e32e43d5843d034e32e448488f709c623d42ef88ad15ea268c18d821d0b0e267c176881890772cb411c8589104e2fec3208c5717d615fa21ec1a7197224242ef89a3034e32e4567890911ee23d4456843d04f20134162443d8b0e26aa162c99f05da0aea0cfc5e7034e32e45d882e5165a08e42c48827033e2ec41728b2d047216245fd8beb0afd067e1b38c570b7e30b441d889f132a264c21e87cf133e268c4d08993165a08e42c4899507b6012c253819f058a1baa0cfc993014a26540b7819e8d731c5c35c483f98ae190235cc6b90c8120ee48487ab11e920e63e78592906b1aac3994831847215c2310c23906522cb42f38b168b970d543e8447b97f62fdc2d841a788f6172c4de82990016265c5f58bf90e2e18842bf81a704722cb42c88a5a905b054422146bd9802175435e45a3856e168a414c6850fe111ee2e589bd053230bc414847a882b26943f18823082a17aa414c00b0e2e2fac5fc482780162fec38b464d891a19321f1c89f07c520965fd8c0f119d172e2e585710532002c5f58bf90e2e18842c4857e8f8b264c5968967031101464cf82391656265402583db0f8a01422e5c8250b9608e45968b9d0cfa0ca458b89970bcd172e2e58c2f03e611ea412cbeb0e2a269411c8329162e2cb45ce8bb105ca2fe438b847b185e04b20f9c00b03e61c5a3e5c99b0f4f1d5c26841f397d62fe20f7cc010016) (q (ReplayFast.packedGroup 6 0x17943248058802b264c1e880b502b600540b04141933e05044d141698fc625aa0a0c6dd033a07ea093c99300fa29ec07a40db82a6036a087c4d708e904264d289ab0129040e0ec814081e71fac04a40cd801e1002065c3dd07a22152027c0cb0f56032c43585c3009a040c02787e7019a2aec42b83dd0c260eac4c983fb055e158a027c7570e42032c43582930e7601344c9844102d226844358993088201341498109016a03cc0af85c30196040c0f885a911261c8439d8127042621441f0810f133e02d44c982290d0607ec31e86dd009e268a087c15b134607541498c2b0b420224087819e83ab0874077877d0e1e082440b4169934a19ac5a981691372268c2cc882b0f9e0f8416384c4833f2edc2f7415b933e0aec12b412790d6264c22080b50e4221843ec87e10fca092c22282290066075407e89d3024e013e0278a68824f268c262851307ea0b1a084c0cb01e621ac2e1899308821cec62d81270fc2111401981090f86177c27689a281e72684079886b1326110402682930196170c08187210e76056c1f0864482b711fc1fe854510d6264c22080b510c2092c11482ff133d03ce065886b0b86040c4c984410526013462d8a2f04521a0c01983f713420ff423f80b101e6020c17f899e82071cec0ac8585021200ca065c86b01961f9c08185fd0c26181c2da83df02a609142b141038206032c3f3873b0b8617144358b6b15760e541d389a50d8e1992066c7e710c1032e3ab81030e76170c0268293019a032c1ec815310d6057c0f885a505360b5c2958993033e1cec2e1804d0526033406583d902a621ac0af81f10b4a0a6c0ad82d6833f1c8c4d1844109d9056e046899e819b1d5c393886b05261cec0268993020611040ad80cd033e0bb44cf419f9326067c435815f05260134093873116d6268c3f084450066177c29580c909221c52066c86b13261104393873b0b861714149804d0c5e08f405a80cd169e0ecc33e89d3090e2682066c99310d6057c2e1873b0f261f440198ba707b20564066462f90d6264c0cf84410e4e1cec2e185c5052601340938731047e2dac4d183e10fc2111401985df126217243ca83ff04f229a451789a102a602c4064862f0cc5056e4d2866b08262d4c3f189a30f9e16644d08861098a146c1f087948207264c435815f052601340ad85b703e2268c2d2829b0c7626844c9899f07b61cec16b868f08661a5c1fd82af020518ee4c9899f07b621ac39d80c909222edc3208089055e29c2295c1530d320332248c86b0e7618ec0644487891a172418982b5043604ec248419f833e1d5a0afc15f02ba0f7a0cfc19f0f6a264c241873b0b861714149804d090e264c1ed899e890f121c0ec852b0bb5121e149804d090e267a295c07d176e1d0c07a419f932621ac2e1873b0e82268c335852b05ee15140cf879307b2099c5d3874c8a5721ac4c9844109061cec2e185c5009a08fc3a881d907c214ac4cf475185260134243899e8e9b054c06643e193260a4c03e8bb707c21d0e53d85608e8321ac4c9844109d91cc643589930882264c27645c5807200f41ec44ed933e0b3c2e240db82ba0332065c0cb01b50b6616c84ed05ad19fe4eb867e8e4305d43904727969a1c860b78032819b033416b45f3933e0b3c1ed85c4886b09643cb410990de0a4c02684350be617f44c981090e2b029407e448782e6121a376c26b0761013e4cf81fb009d1bae61787f918591b962228721158510ce0588ba6872f26845458432865b2ff41cb832c8db31f8c49c463b8212198a319c6330eee18ec16046d38df20d12362ccc3199a303466a8d110ada34ac3ae83611a7a34fc2e98d1d1a491b0e616899503c2164461186d50c291ae623f86868d6f268c1fa851a8d131a0c47a439f8f6a0f741cf8854872f1ed4436839710ad19e60ee804300c519164cf83010e8519063fc8a788c7b0c14058836487bf1cec322437f87fa0f7a1bcc37914220dfa310c21d088a2b42307c993051e2b822d1c5370ef513664c983d109b1166e149875704b9163e2a288548013245400442f993221a2431e880305f106360c689948ae3120c40f44bf868a267a233c4670a6111de1de860e88eb15c4233cccd19a910a64c9808100960f2405084be87e300bc10d433d867a168a1d4c58513650c5e19e82b7062d0d56281890d0439046608c83f085bb269428b85348597151c1fe847483df1ab40fe8413132d040e3d98429156500564cf8017002a07ec16540699326040c2c7404f84f201a4199402b809e1ab4015835506b2266c4db83a90c3100ae1ab802b1346269444f835b154e265a027c357134a00ac4d1889f0826265a015c9a1009e0d5c4d2835b03de265c4a182dd028e00aa16ec44308cd07be16e835706b616640f7899685bb013c2538357134a1f3c44f890b0056012c027899b051e0d541ac89b704ad00ae25382cf06b2012c1ed814d005607ec19d404f809e0d5c1ad847706ae26941ad87cf113e0a142cc82dd132d11de5538996809f0d6402582ba8057053416883550be207ec4cd8a9f00560a3c1118357134a0d6c25382cf00960f6c0278357134a250c4cb404f8eca1f3c14688ab113e1b0c23b837d128a01f41bc804f01fd0ca6194859b176215ca30cc99b01760a3c12e4615932e2c142ea451196222682283c5070a22262a307c0350f99) (ReplayFast.packedGroup 6 0x268c297838905c216640e980050b02087207ec99104de05bc00c87f913461acc4a187e3082e03f44688285091a06bc62141a3934617ca0bac9a307ea16aa07bc9910d6603dc4d185f281ef264c12784eb013226844cf86830d0a10fc0ba89a3059e129c359894301ee105c4688285091a00e40d781a2800b242c137816f0032268c29788e505c200140aa86d08197268c1ad82d111a2053422140719286268c16784a70d661f8c209841711a201c421580cb06f9039639d86b309a213ec2ae86e30dcd03761ab835b0ec9031e3f5823680f326844c8826f02de031c3ab86b301ba0ef401c80e500f219341018b65091a2d5c45385e1000a0adc4d4813f06220d64029855b01821c0c34a8ac707ba182a06ec991014e250c35983bd007203743cf805e81bb12344c88039077a0f4406e81c1056e0d64041831101821a5206fc6b30402093a038c993014e0f4424d894313461acc46884170372146c01f80708197264c05386b3003201a404c82930cd101c60e1890b043d01be13780390c99013e0378071019601340fc873b0d66013c06f8071009a07ec4cf84a7059e04241e087b110a901be037816885071a2c1c3838480df032c03787390cfa1c6a037c06f134107e64cf84a7058902564d1854d071101be35980cb1322013403782010d9a268c4a187e311a2105c28d824f03f223944cf8095074e1532101c2cd01550806342817513461acc4a187e311a2105c4c8875706561e7c245801906ae267c2a684a70a4a16aa055c991077a00e42468b6501560af2037c7e300dd07ee16d843e83830b3411e848d02c2086c1fc80dd0276164a065c7e312d6268c4c985b7019613b20c1c293030506e64d18993014e1acc4a1841711a2146c0fd8161114a0a0c0e081b90f3107ee4c983d1014e020c05a84d90382242a0fcc09d133d03763ca8991014e0ef401c848d13ae1a1c32a80dc80df01bc23081f902d105c64d183f50d6e05c20fcc9a30be6264a037c06f14b605a403786b31342264402687570f3e00640fc899f13460b3c253804d01ed07e61a380fd8d6626444cf87570f3e268c16784a71286105c468890b06fa00e408482f100bd03de11b87ad02122152037c06f03f2268c4c985f280df264407b806f02d103de56789a1009a32e42468beb01ed01be3598739134210cc33e8993009a268c2db8513082e1adc0b88497094a12a449887d301fa01a40838101020a0f2429784c5159a01ba07bc94305ca2c5c22a89910f8a080c23e899312ce2cb45ce847b0b62002c38b81e117621b24180836709760d4c66084d708ce351468e8d871342268c2db85130d6e195403b8c2d04ca15d4251856d1a521d7438680f7054e0a541ee877501f903de5ce8db9180217540b482e701ed060e147838e82e3264c33e843312160f2403b80fd0526190a0afc99f1346144c1ab8095079e0674167877f03f505064cf89a303ea05020aec599096505665518de510e500a60b8802882a72d642004109933e0f742f4871081e7101c0db40ef88ee275206dc40701b5037e0ac873281bb060c10f40db82e615c204ac5d7133d01de4c9828f016203f2038c9a300e202544cf86a501b60b1c21e8077134226943d582d70c6e1a9427882db0d4e056426a839505fa133a04ac99f01ba01c435280db10ee057c4d182c70e7619a425e80890f82025438240dd8d4a036c1638076812b1a4416d86a702b21354125835480ef1eac1d7407181b6268c163873b051601c403b80dd07ee151c04a407193460b1c39d80df01e6267c0a982c705161cec4d180db0abe11dc0ae87f514260f7c334820102b21ac458780ef000201c44d040f381b6268c163873b0dfe03cc163828b133e054c2a484d081e7269408486b30969037e4d280f3012a1acc3f4848681bb1cec2ab866902b21abc3588503145d01de2a2847505b101c628b83cf06060c940558b1304360b0c038807701be037462e439584962f220a9c0db058e0e540a9810d0dfd1476144826f0ff207f4134428b93460b1c39d854b058e267c145810d02a61cec0ae87f50cd21acc5a389a085170b1c4d180db10ee1cec37f85ef0a3a17d44d0828b134a1acc44f82f90e651476163873b0a3a1a922a5c9a50d66227c3998aa702b21a0c4d5415385b6054a17cc6830cdd0a2e37f83950b861cec28b815d0dd20a2c35989430aba1f8c3998251088a1e2c17c43958f560e52295c03d0fad14764cf83c70ff219a2267c8870c121f6a25bcbb9096d12d63418732890f1114399447782de05d42cb44758d662692220c2ed068611da1f9c17306fd0f66192803085b3152c33442018d5e1a0c321415d8d5a1ef206dc201134a036c4cf85c30d4a0b1c39d86a709a20a940ac815d02460f620aec15d05b10f7e2a485568403268c10086b30cd5080616380db0d661cec25a899f05da0f3c10043af8d4e05641cac2db145d0c062ea801c81b70b1c16d873b133e036c33485970d6205641d740db858e0b6c0a989930ff20c0430780db0921054e150886b0bfe18241ef869102a61772180c2c70f910bfe1928401002200c216dc6af0d061a9a16bc3010a8a0fca163c04f0d490aee4c985f105b6086a157c7c301910a6e622856c84af11bc3334213813a0df2104c7290da507c6611871283ab3304087419f9846133a0adc9a30a3a16e202cc993010e)))) (q (q (ReplayFast.packedGroup 6 0x2e744de80230b2211f40f087a7162e2ec42b98c230b62315c19586a5049e1114000868301ba092c3d6872b0e7a07243a98005134a00744cf8de51b7200a465c83450976032c01187a700520cac352824f088a0004395809908c2267c05589a08197351442b88550e3a218c1ee888708da0b0401d406182b6268202cc3dd079e08fa01dccb9185a2e744de859108fa078461185b118ae26846c383250d8634240ea89c912e6365c167803b009d00a6011832b01ba1354352824f088a1a0c12587ad0e561cf43a98005134a007428b899f072a09443be85c10bb20bf444388cd178e26c44238b0c8047267c00e810d13221cec1e385610ff2264c14a83db009600144d286a509a21c8437880590d2229c455d401d9342267c00289a500c2268c28983f5013a1adc2538175059e008c3ab86a50f4200a40118005134a00743d580230eae1a943d0899f000a269403089a30a260fd404e86b7094e05d416788670f1a032c3cf8019089221d42a68162803b0074065402980521e7c00e801908921eac433878d10ea15341e14029800a268c4cf89a50a260fd404e84a702ea0b3c0ce81570c220ed40af401d9972008c3ab86a50f42267c00289a500c2268c28983f5013a1adc2408d990baa30045ce89bd03c237946dc8d1d0f3e00a40168019089234245958beb172a08e414c857f17ea361c5d88c0b0df6007460e84bb033212e40ea87371a5234f41b087670a1636c46d0873f154635141ab854c819726440ab8549069901864d080ef1a8a032c0b780df04de006401185d518022e744de81e1133e00146f289a51b7234740728329199a11f435e80f719720d14016806f1a121cbc5f58b9509722fd439b8c0b176200742b98b1b183a1be40cc8d29139234f46888aa31a4a15a469c8a7f00c103de19587570d4a1eac4338c5b047e1f84443887f088a0bec35a843b0e7a240444c8bc71362254437e865f0bba16040cb84db108103be06580df133e00144d2812281bf037c01140e5962e2c5409187570bce0b6c41440df9322179c342875705b61cec352832b0ac2092c43587ad088a13543118861121a1c142fc87c08197032c4d040dd8d0a148a065cc2d173a26f401187a7162e0ca423e86bd18ae161c4c887570d4a175460081e1133e00146f28db91a3a093c23b879f176200642b98c230e26138c06e80230d4a093c395873d0ea6267c00280cb1349037665c848d198234243438beb0656135c233810f172a307422287371a522cd40008d3d0dc234446928d3906e215a40558d4514fe127c3b8836e8157264401c848d01560bb41de85c881971eac34286830eae1a94195824b072a13542ec82510b82221c17e8bc71362226415484e712a2022437e837911722882011c9a11326267c1ed804b00461fe444d808302de00144d280cb132209bc0688b650801032e39d8993133e0f6c02580230ff2226c041828f02de190400289a5092200f406581bb01a212342008a8b077e081409d8561037a29ac0d2811503be2b32065c993133e0f6c0118641092200f402587f91136020c0b78005134a090c068815280e305b408140238196267c00289a51342030435280330d0a092c269829310d61c8439d899307b6012c2468071047a02d40118a8b080204ec0818789043e01f41f0831f063605ea038c5c30e76171406086a500661a14125807105421ed43d883e118121b943ca86e30cfd032e4d08ccd173a26f4596823908fa1af46168c5703c2050c61187130e52264c4c88967162e161c3fd899f07b6012c2ea8c01000a37946dc8d1d068a17cc2368d9717d6307459a8cc3181a33542b68d290eb61e0c5d88b79050e0dc42b4806114fe351405380fb1b0e1cfc6d0876d0a1636c410680c78686083a014c9a303ea144c16784a7033a0f6c025842500520cec20683a500da0ba2060c6af0d0600ca04ac67d120e177a03bc7570d4a03bc395403f932600fc088807680ab0bcc02a40799322170c43581cb145d01c60198b6b0d0a092a034c3830cf2087a02ac039091a0ad45dd40238586008a002c169000a267c0ad89a0809f0b3c253832f010a0d2a01dc425073e0212015c325074900160b489a3000a267c015812d132617ca015c9a114b626444a189a3059e129c39c86b31326012c1ed8183176e01f40f987f900d214bc0ba84f516a61f3c0ae40158c5203fa002c169000a267c00a86b30e420f3c4d182cf094e250c2e1886b0fc62054468803b0f9e22ac25989a10782114c4c9802b15fa01cc072403b93461acc4a187e311a20f3c16780dd15e226844d186b312861f8c468886b0b860794253873b082e242c1be8003032500564d180051286170c43587e3023a066c34f400582d226844cf80f700e20054027899104de05bc3fc830313460b3c25386b31286031c06580550f9e22b4455828d0a12242c03c84450f5e09f404a8005007614643eb80df00bd015635983031286032c063826f02de00643fc83cf13460b3c25386d915de25042a68377088614bc0aa814702ea12cc15688e50c36015406087e906720cc422287b5035e071412987d704d2108c01d827d0329037e0ef81db0a2900564d1899300960a3c00a407181ee01c406f89a080e303dc4c8899f1326012c1e780a701f6050403889a081ef26840d1899301ee03f44cf4005921609bc0b780190eae) (q (ReplayFast.packedGroup 6 0x2684352899f00e2026c01c80c701961ed40b8803b0e422c5c05a40cb800a01c43ec8b6b162e02d6596883103c2264c4b380cb08fa1af40028183133e01c404d802d199a0d1439789a11a1212e4063820d197235140c48d970baa30042e68db90ba6361c5d8848f1846013c6058b1b0df21d3c3868767021e0a8c083856f1b622ce455186cb1a2203944e4409b8fb2316a038c183133e00142d086a51342026c220848d00720bb419e821f027a01bc03887ad0cea10d2038c1831326267c04d89a108821234176833d043e00e45dd82b900aa03ec4c983d50606012c03880b5043503ee00285a10d4a05ec26a80fb0d062b4434483a302ed026e00289610b421a944c987ab015e11142ef89051202064c43e88831132026c35a831b178e16544d880890ce21c1c45888b311e5064e00287d9179106264c985f28307268c2f9899282f71a1404d417785260a3c32141718f661ec42d080ea820b2694359835081fb1a940028855020a0f9c07e8647011202c4573416d843218ac1f741579502362c096c12d122e15bc0838157054505ae0f086ee82d3003c1f84163806a0d0c188415f83c2032a0acc737112e1c340ac415d82722fc20abc4c302a71dac09c84811b2d050e6c5812c828334e41b641398e7e1da2096c73f1b4504766958d3e822b34a43ad400b80161c62088c00b0e2d043e6f28576820f3794554410590aa07fc42b410394de265207ec2150d2503ee223821c81ef1354310409389be024a037c16f00dd03ce21689a0805f05dc13b400d801a00ba077c209133d03960cc8beb0b9d037e5e68bb117710376342866681af035c61140db9346129c10940d797621bea035c06b02d5032e0c48bcc818312e43a740a1934a2564404409f8e722e9a049c1d107fe05541498976810722142808ab3086101e6442868311e21a143f688548077123418b803a80ef140416d860080d3081409a404f980217542df40298d9e18d43194005800a00a40278407134a1acc3e78412809f00a400289a3009e1acc33583fd1341013e0148005134a0ff44d0404581060b4a014c005009e00a4046899e805300a400280450d6619ac03489a30fc6250c4d0899f05de1b745c68993146203f2034c9a1000a00a44d18275133d013e002804f05de267a027c005008a004c4d0837b02d2268a022c029000a26844d28547103a267a01dcb27043d00ce0508a0307ae024c189402980520014046899e805300ec35980290eae001403486c1009e027a014c06900f201dc06080050052264c01c848302e600ec35987e316a6104c3dc859908f223bc4d082f705ea204c28d865510da00cc12c809b0a722d6405080448183001403c806901e6267a03cc00500761acc00980790eae1b0404fc6b312861f8c46d4095829a0a1203cc993000a01a423986dc80ef00ec0b44069807605a44d1403b80760014046899e809f2684002849d01b6013c4cf405b965a2ec437d403b9342269401d8069133e013e195800502e600a423f803901a61d5c35286b909420fcc177853b0a66013c03b824f01e21e7c433886d0b5a293c3c381df0bb623c422288ef16ae0ae404f858f0cee0cfc4c58421084e0aa40e3843900b62d6a034c005134a0b5c4cf404f86561a9412780dd0f7d00ee4d08005134a00ec1f9899e807700ec4d0403f973a2cb411c8beb17ea30b436a8b048077001401489a50d4a264c23884730076264c1ed899e807700ec0508993129a05cc4cf803f08020a4c3cf8b64807700a4002849b007500fe4c9899f0076012c117403b82e61ae423f8993133e1cd4164804b05860ccc3ca83690b7604ec03a40338cce24dc34282f8805326440148993069900a6002802913460e2a014c99f00522694359866a80532644060873b060a26844c8800511e21a1416b8a2e80332c3c0194005805200144d2899f00761a944d18513094e006439c8a5b1326012c0b889a080530064002899f005200ec4d089a51346144c22186b7028e26443fc873914b61584307803f0cb100ee00289a5007600a44cf8019009d01860178400809f26843fc895b14b6264c307804b07b60a3c0808105020e2edc0448083005e10043488181001e081455983c90706168c39182c3056e24c419884ab093207dc5668396807700a4002899f0032264433e85e713261fe43e4895b0076264433e85e713261fe43e483db00960fec3ac860f12b61a9439c89a506ae1524176879310da15842e1869103962acc26a80950d42124a01dc3db00960fec03c8691156500a600c86a50e722e9a011c48d067a1a1c01c80690706112406b87cc803b14bc09c4019803a267c00289a500521fe400c835d06be0f644d04019803a267c02780230eae1a94002899f003a00a401d879f08c20cac00c80590f621ecc55984d50c421d844d04019800a2694014899f003a008c230803b0a3a14fc3fc87570d4a1e7c00c89a0809f056c4d04019807207f414485a30a2e0bfc03780190fae15ac1c285548077269428b81570a6a2682014c02306561a9400e8b9d133e00146f289a50f4e1cac12780dd0ea62c5c5d8873d0d061eb4222857300020164014835f009e092c1ab83811a1207246168b9d137a164423e81e1184616c462b871f097208fc443878d10c6351402c80011b720b0401d404f93460674212804e8053267c00e8061185a) (ReplayFast.packedGroup 6 0xfb42ac880b100e19dc42e82a90211026e0ac80ef0e262fd45d884b6812f267c047801f133609bc1314017803e022c4cf808f133600345f582990d7a1754600800b185e315c1b387fb009e015445087e112b600fc1958ab3121a00046668db90a5208842e38d87012e02a42968d09097204ec00b4097803e267c047899b04de098a02ac01f1336267c0918d45011e00fc195804f01d6088c02d8d97199a36e404585d51802002c6178beb05321af462b83670ff6025c4ee80a908022a2c0c0803314d60a441408d0909fe13f425c898b00aa026c0a484c11b0e01c468e8159170a08b462c84890932227420f8a468137007c617803f01163334195804f01d6267c5f5899b011e088c684805505321af42ea8c010016315c1b387fb0972048c6a2805b1b2e36e4294809b007e007c4cd832b009e03ac111899f012e02a4200852901162fac14c86bd0baa30040058c2f18ae0d9c3fd808f1a1212e46668db90b8e361c09d80168137130411080931b0e026a038c5d112c201c204dcd1d02b1015614c86bd18ae03bc3898bf5176212da00bc01f13361004019828105222a2c53584ff09fa262c6848181002e30bc04582990d7a315c0918d4500b6365c2cf8055038a06b44b08bb1178634743778bf50e2603bc0ac84dd099600d408f4097803e266c4cf808f04de098a049c8850fb207aa02ac03f003e266c20089b700aa167a047c01f13360182046c7550cf5016e28984a7059e0fd41d684c7029a113427b4053820e2fd42b787131b6227240c78b3880131d7c4438008809f267c0ce805b011a268c00f899b009e102c270852d04de098a027c03f0656016c4cf87e3003e266c04785490a7e14dc272804f012622b44d08ab3131a2674029409380b600fc3f1801f13361524195804f09ca14dc29f899f1346144c14281550d561024559839910ae21ac02989a0811f26844cf819d011a007c4cd808f015a02a4200408f803e266c137826280a700344d184a70b560b3c0ce85130a12113c08b8401015215ac06d803501ce038c454805307960dda02dc05b133e056c4d0405b803e266c02d835f06ba267c0ce83f080b7007c0458c010baa002c01f832b1a1202344d18513185e266c04987cf09de10dc2a385490a7e14dc4a58db91a8a26846c386b709fa2fac14c86bd18ae0d9c4cf84a7081e01b42d581550236115c22781170832107404789090f56016c4338d1d10ae1f842bd88f7199a1fec25c8097046a34cc5058c590ffe1984003864f0d3a16bc1088778812f1cdc38680b51546225c077871317ea020c58b85c30e8e15f42c685590cc619442ff854e8107020c0af4093807e0cac04689a30a26007c4cd89a11622073c27e84ff0a8e152429f899f094e05d408b8419083a023c3d5886710f61f8442b408f9346129c0ba844f0a260fd404e819d05620fc42b580db0706010c0b1803500c6079c4ed408d803e266c4d0899f00c3081c1028060811720c4041c68d165501ee6dc856e80f3126403bc1e3041501d64ad8ab30af60732038c65d04f61ab430e405b8a92221431840578eaa1d7c4d8405582aa1872027ca45152100fe00f868d132500ce4cd8181040a20f2016c8690e92192a010c9090f5610ea00fc0050142268400f899f08fe001401082ef094205cc1fe82cb05ae203c04180790d5e093a011cd87025a2682010c993003e26840028021020a00b414a8033133e05cc046804b0d7211fc0bf802310ce1eac120402385de00e4011833d020201ec21480f50f3a16b41d04033803e001401089a1020a0b5c4cf402d9326267c025801f09422684010802d007e11fc0b9800512c21684352810507fa1f6401c81b705de034c29985470a76013c62d80330d4a1ec43d988f1156603dc12c876080671dd41908a2304820d3c1ce8b21061a21a41a0833f131600cc5668233027603f40bc80f30e8a244c49b8b7a809f007c0028021020a267c4d083fd036e14ec299802d007e11fc0b9803901a60bbc4c980c70096128434389610fb2013c04b803b079201544c989a1003e008401f847f02e61a1c4cf82ef0942013c04b83c9000a04141fe81b70a7600e406980c70b421a943d887b311e22acc07b8229027e1d844eb809903be0d940bb83cd06e62b34184807480ab2dac02a83dd073a272c4c5808900ae024c07480ed03220c3406c40558fb2163a027c005005a1f6462d403f811a267a016c021000a041400f89a105ae267a010c9a30be6264a00fc005003e2214010823f0f621ecc58787d90a021eb43da867310da294411289a1005a007c52d402d891a00e43668797027a178405888208043001400f822513421a9452d875708c201dc3cf80550156267a00fc0050fb226844c98071003e00844cf804b014e00b4045816700f60a5421480a3176e316c19083a1073e1ec43d9886d161e023c246803906260c5415a8323043605840a58b65013219b2016c0a71a8a267c3848b2d106236e400285d31b0e268460086a503c2032c2e6809b197200b41a28d0901ca02c4375809f01be33345ce803f08fa1cbc02d80d717d6272466086bd097230740278d1109ae2cd407786cb093e1b14551877302ad0396038849b13260f6c4cf40cb9326268c2f940a7932601c44cf80a707aa126a05acd871342268c6cc848102b901c6038810d133d01c600281831326))) (q (ReplayFast.packedGroup 6 0x1d64cd85650e761a9406e8a9080af1fcc02b4073932221dc157400d932e003454c40718b062002011c15f132900360068995000a265a006c997134a1aac4d1800d0be62652006c991132610544ca899b1342267c4d189a512860b3c25382ed079e011420987cf004600343f188d10cb501be60085d5170d016e4ca8bb100b501ae4ca81e1176226444c989a716562e746178b1517d60992031c995094e05bc4c9803300e501865308053025e2984029812b0315016e0f085ca808f011c1fd4029932200a40d0858b00b5017e54480fe80b726440d0803d0eee13742de81dd0b3a0fa202ac59500a9016614789b704b9015e09a899b15120a3c30b4055978e2052029c4450bcd013e29e88dd11ae14f2026c0bf095a0f94158404582de0bb402480bf1239010635f824e807f006c1ff40358a8e00d2013c21f004e0ffa01cc993051e02cc022403587fa2072010c8ad0bd5007e00f8041043d007e4c9810b01f1005e049853c8007000c4d28017113e008200bc9a1133e268c0018a99059e129c4d286ab003e266c137816f006a110c0a6814708261f8c3e788ad0a3612cc00b832b156600e44d18443028e1f3c16784b3029a0ed40fc4039959e215c20a823f10da00e42468109008606bc1be81ab00be10840548425062500d600189a50d5616645a9403393260a3c18f402380d6268a010c9430d56255c36c4017932602941e4860e801b268c1ad82d111a20252005c9a50fde227c19b400783ba07640ef81db0505000e4d0899f003e266c001816f04de002c29b853f00de1234621800d000e02a42b5852111ca0e0c1c281b503660b0c15b8c2908ca2b141e583308017267c00f899b001a000c00580a9000e2682005c01f133605bc2bc80611341001e1df84008007013c00f8003007e0cac003807500022684192800a800f007c00189a1000e0004192800b93360a242968520800f007c0458003009e266c0fe889112b600fc1958ab3000e26842a4899f17d60a640108cb9034e33341a2872f001a361c6a285370a7e00241f18db9185e15ec11f80590bbe221443f89071206347401a8017176205ac2bf8c57163611b468487370df21c3444b8aa30272043c15181070ade36c459c8d97059e02141928400800f007c001804f07c6266c0fe8517051220f40198185074a1442001c04f13420f8c00f899b133e000c0c3854706fd000e4cf804f12b6007c045803f185e266c6dc8ccd0016152429f85371a8a0cac0048ab31b0e008465c8345009a069c0998131026e000c35180750e5e1c0409587e111421fc42ee8a17162e218c43482791226020c5d8847d00aa1af462b8b1b08da001c031874f0e1a016c6c388971546008c6c58a811a4a04e408782a3020e15bc6d88b391b2e17cc6848b2b1a2216cc0f889c8809b007c4cd800b0a92013c4ad803f06562acc00480531b2e013409587e1114224342ee8a170e0a218c43489130db6231c46288c10cee2014406867100ae26c438582210d361982026c0531b2e007c4cd899f059e129c027800b0a9200fc195895b156615ec075823f0bbe042402686990f45018e5ca83eb090a0d0403b40079b5236ac1608469000e01e2010c0210d022c7a029c99f068a007c4cd804f0016152401f832b12b62acc6c380091a8a14dc29f8ccd1b72022c617805302561f8445085dd163e285c43188691972244c01a81a7002e2ec4397816b08fa1af462b8b1b08da01543a7870d0ece043c15181070ade36c459c8aa300b6225a029c01f1336267c027800b0a9200fc195895b1566361c0048d450a6e14fc6668db9011630bc2bd823f0042177c442887f120e240c68e8017006a014c39b870d0ece043c15181070ade36c459c8aa3112e2ec425b805480b7347444285d112c227d43c78805105d015665c8345199a11f435e8c57163613a44e4871317d62fd2029c3451972069c397846d1636315c35e8beb053100d66d48dab0982137416088df00860d0c01a80070eaa05b408f84ca802f226401f85530a5208b41f585af07da010c1a1803503d21a6c046812100c5002e6668db9133e007c04585d51802002c027803f185e266c195808f002e04cc0988137097e1a8c03a870100020034091805b1a8a365c5f582990d7a315c1b387fb1b0e014c05280a90a5a2a2c0b4803314d6282c14982910502342427f84fd097201e402a8d09003e30bc04582990d7a315c3f080ef0df21c4c58d8bf51972020c3be845b162d01560ac80971a39014e00f808b133600345f582990d7a1754600800b185e315c1b387fb00b6365c0918d45007e04dc0998701000604c4666826304e609b468484b900a634c46998b85172a0e4400783a51622143c02a81c680a7014c4cd826d04e600346d48dab08c627e4234856b080200cc14882e313b6262c038405380a60a6435e8c5701de1c4c5fa8bb10ddd014e3a781590e1a34743b38a51015e043c58b83490106014a04bc8850c1901e64c5846313f2132c4ed8071870e0f2c08c40559316122403c4017809e01544508001133e023c4ad803f06562acc0048ccd1b72007c04585d51802002c617899b001a048c02d8d451b2e2fac14c86bd18ae0d9c3fd80170292194c2608d87012e02a42968a8b136e00cc535807105220a04684894b09fe347425c809b0fc234cc2a98811045a316402182310932) (q (ReplayFast.packedGroup 6 0x2a8c0248ccd015900de00688a31322170c11180d1049613543548992806301444d24011816226544c885c3002226844cf899b13260a3c4d2879b01a22a2c025848d02de264443583db037601ec200892d13be29ac09d802f04e201944a584fd077600f44c5812701221e540d882c3066100465f5899f068a342401f899114a234745d88b15173a15cc050845508fa26540f0808d022230bc62b8367133602c400887e7134200c42ea8c0117fe2c1427185c310d605bc01b83271a8a016c59a8ccd013a1b4c60c8d8700d900de2468d3300861ff401b81dd012100c64d281ef1689004601f899114a234744d38d45016226945d88b15173a15cc050845508fa26540f0808d022230bc62b8367133605bc43585c31a12216c4cf8ccd0ff60d144d0848d0baa361c5f5819f008a2c140fe8205040e01ec39486d3180200440688095053a00c4595870d183208ec0378c1307621dcc021811d009901166c3848d068a34744c889a7016230bc5d88b15173a15cc050845508fa26540f0808d18ae266c0b7886b0b8634240cf8b050e521b4c04a870d008a30bc5d885730142115423e899503c2023462b87290da6266c0b7892d1a3a2694144830f052e0c94138806900ce2cac44b82651546029a022cc0100b62cd460c8c131a4a04745518049150202b40218b2b03ba1814020403f816226944ca899b02de267c1768045007e26544cd899f008a0d1405889a517622c545ce85730142115423e81e1011a04446178c5706ce05bc4c88d09001a269c03187e70fb234744d082dd00f62c4460086190a262fac2ea8b2b00d6365c1a980a3013a138c14d8c13011e349408e8d8706c2008c3b88ccd011500fe4c9828f0176012c31f86190f360c7c102854107ca26844ca8a8b05660ad43ca803e80c726544cd899f008a02c44d2806300f62682031c00d132a02c44cf8009133605bc49689a100c6252c4a4894713220bb44d283570dd21414535850f080a100c2568657018a158403b83b680c72654058899f00c626846178bb1162a2e742b980a108aa11f40f0808d18ae17546008bff160a266c0b7861900d6027459582ed068a26444358d091276006c5f58097999a361c37c8b15173a15cc050845508fa0784046811118ae0d9c2ea8c0117fe2c142718991134e028c609808f01161dcc08e83611802175458a81e1173a26444d380a3182633340458773091a003400489a510d6170c07886e90a26010c6cb872d00462ce41b5876b1972026c31b8029014a0d22047c08f15c6025a031c9911336011417689a502de21ac2e181ef15f20c3c13f80bd07560e6c1388065007a268424682d50f3a141c18e40238e4a2ce4011876b00c60502058c00d07c502be00683e2815b07845ce8c2f17d602b2033c99511aa0e340f68c590932019a056cd1d01c21dc42ea808a815700344c8886b00e203aa054c99f13262644147804b15ce19246048127016e033410f40a78092306415540838a922a0a03dc205040e1002036cc130e1a225c692804d95460132034c4c9166500860a181530136008415140639a6234cc46a809b10920d244fc80a4809b2a04024c9a11b0e008a021c991045a2e54311813d077501064c8886b0ac2068404c852a804b1ab42b340238286054c04d83490043041c04f807b0902365c469401393221d1c258400d8046020c4c9800d134626841fa80210026147c15f818d02fa0102010c023001a1f8c4c889970b86250c021886b03ca20544d08b070106264c35589a307ea06fc0108a51139a17ac10b885715de24e40cd899f07ba21fc3da82cf129e0b7c31c87850812169c012848d0a4e0cb4217822b0726212a021c995133e008c00689a313420fd402189590106264c2e88991132e1f2c2a480490b86250c35581bf0fc6018c022816f091a01a402683e508ba21ac13082b10d8e15042cd82630cae097c37a827108be22240b2803d0752113c228831880472654011806d133e268c0068407036d01de118893c80930a4428683d3060d010e1ab80a6804726440418993132a01b44cf800d1346008c5288043008a26841fa806907ca0ac428986de80472654011899f001a01244d180a707ea2682036c06d001a26440418993132e1f2c2a48023132901b60068083132626442a3834d132d010e4cd85650c0204a409786831041008e00689a300460fd44d04023933e01244d184a70106264c4c88ccd068a2fac58a8455134e2cac011847d132e294403b8c2f0b121cbc2bf8c571a3a35142e187cb0baa0b3c00685131a12366420d806d09e630044a58837160a03bc04a89a11b0e1204386876701360a8c083809f16722a8c44b8a0b172a193c021810905410126006819d1346129c1678991048a0e940248108814f268c25383cf059e144c2d5806d094e0bb44ae854d0185029604f810681470d4c1328cc304a9024e09b814f01250106020899a814311540b5899480f736cc03d409f9b6201ea04eccc309ad026e6dc810e812f14c408a409589720452047c5310e9d023661185b081172de44cf40178c46005a00fc01f1325016602c899a810b1aec07b407984b601da016c907005901d60a884a703ad018e4c8807512861f8c4d185650e7628b43fc8079134222ac2468ac9077220e4031407180e22642041c9a30be6265203cc943004228aa03bc0051329) (ReplayFast.packedGroup 6 0x4cb8003133e0004004899a800300344c8886b0016001400085470a8a090400389870f660062006c0011342002c1fe81b71329002e002800b0019000e00189948013265c0048001132a061c2a3899f06fe2682004c005134a1f744a1844b001900164cb8005134a02ba003c00113221a0c47887f6800b00044ca8997000a266c4d08035133d00064cb800d1322001c39d801113421a945308995002a003c40d8a5b0cfa10cc1528993058e28cc07584d500020022007c99f1322001c35289950e42004400a8a61001a268400585c310d61f643dd806104820f744c982ed0042005c34284450026006c4c9804b047a003a00dc6830fbe007200bc99f000e004400a899110d60904176806113261eec1ee873b0b86171435289950e422684246800d060a095c2ef80330c8201cc2f6803a802b26444ca8a61001a1a944d0873b0f6a1eac3d987b114e2267c0758079010a014c2378293027e123439087891326012c4c8873b0b8621ac2e283a113a600ea009c9a1132a267c3428683001a002c4c880130d622c3c3008001002a264a009c99110d626844ca899f0d061a143f6800d0016004c5a68995133e264439d87b7028a003417686830d0a1fb400587ab0f621eb412482271326005c1d9801e80270dd44c980150002004c2a4801a803f12344c8873b0b8621ac2b085c507420c5c00f402185260a3c27c401d891a00344b086a51322170c39d85ef0192099c00e803d0e0a0c5c33f8795045629ec11086d714d9004e1b1840300250056025829507aa2644192823d0be2086c15d886b010200542f7401b94260f141ea82ed1322170c39d8b0f049208742f1846b0cd2089c044801b132a12345a682931516012c192879d028a03d415d82470566035200ec833019d006e1ea80b9008d005e11e824d1516004e3a584108023001c0028994801326541478a17133e09e42a1829f0aa200e4570807d058626dc2fb8026800f266c4ca8011000e2684004800d12b626442e1886b144e004c038824b10ae26444358007100200f400683e3134a00244ca899b002226842a480bb06ae267c01c82ed153e01ec54582eb00b1004e00683e3134a004c2668ab280271ed44cf83db007202a2004c007132a266c00889a1132221ac2e1800d002600240388a270c52189c31286050bf6180c00b801d0042256c195824b010602ac26a8ab310b6243400d8705092a197401286f680430a3c16e808710b6092c114899f00960f6c264805e80370cd44c84017805a269444f89430fc61bcc50b84af0c3d00264c885c310d6289c3128627005a00343ec801b0012005c34e8054803b00341f1401b9322170c4358a27005a00340048093002e013c32e86608023001c4c8886b0e8e170c4c9845f0d321a3c038800d0bbe1ec419580ea800f26844cd80b1134a00442a4899110d626542e1801d051e267c02580d107b6003c5288d1d132a00744cd80b1134a00444d0899f0be6365c5d88b15173a15cc050845508fa07840468111185e315c1b387fb199a012c1a2828f091a15246a285370a7e05bc4c8886b0b86342400685d50012001c6008bff160a1ca436980951b0e1c340108d311a66010c5c28391076209ac081400f891a05bc4c8803908020c94007813b07761e24093821f07060b0c15b801b066100864c8886b00520032003c3db01a2012c147816f13220c9404384c900562a2400380ff0c52010200ec9a1133602c44d280110a92351429b853f13fa2ec458a8b9d0ae6028422a847d132a07840468111185e315c1b389911a1200344c98b2b134e29441858d1d133e33343fd83450e521b4c04a80091b0e1c3401083451a3a26944ca816f132221ac2e1800d003a008c6cb80288043300414e8c191826349408e80ad15460082014c8971546008459c8a810ed6349404d8c130546239c0838cb9013e18dc0144023932a0a24246816f00ce1bb4021401d8a2e2654144816f124a0fd4167815100ea0074015805d00fd00464cd8011016226844cf8037134a01ec5d88b15173a15cc050845508fa26540f0808d022230bc62b836700221f3c058800d1342266c5f5819f0c2a138c4cf83451322170c2ea848d1b0e26940b7886b1a1224b453584ff09fa008c14786190f36012c068805713be06ec6a28401020600c46cb8099027604945c28c0104ce1e24089805b09ba2cd404e86f901821c343b3809b0692041c04f8b391546225c3658d1d1826294459680a28047003400889a101621f3c535894b132a266c0b78bb1162a2e742b981e1185e02845f5819f0c2a267c1a2899108aa11f40468c5710d634244c98b2b134e0cac13284d5013a088c01880230fb2294449d82ed0036025a011cd09133e0d145958991016200443e7800d1342175458a899503c22e746178993134e2fac5d8832b09aa088c0188c010146304c2b980a108aa11f40468c57033e1854132809d0df204441b384e31b0e347404a8d25023a0d8401f800d0022361c684899f068a30bc5d88b15173a15cc050845508fa26540f0808d18ae1f3c05889a113362fac0cf8615165626444c989a704ca027437c811106ce138c04a85c30baa0cac26a8223006230040518c131a4a04741b089a502de21ac1ab861105d6365c011877105ce32e422c862d0cae26d4256813b005e06b40d4403f9a8a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400081008204000008040000400000000000000009020000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400081008204000008040000400000000000000009020000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400081008204000008040000400000000000000009020000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 77, 84, 87, 154, 174, 183, 206, 213, 219, 228, 235, 250] 0x400081008204000008040000400000000000000009020000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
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
    exact (j7.mp hpred)

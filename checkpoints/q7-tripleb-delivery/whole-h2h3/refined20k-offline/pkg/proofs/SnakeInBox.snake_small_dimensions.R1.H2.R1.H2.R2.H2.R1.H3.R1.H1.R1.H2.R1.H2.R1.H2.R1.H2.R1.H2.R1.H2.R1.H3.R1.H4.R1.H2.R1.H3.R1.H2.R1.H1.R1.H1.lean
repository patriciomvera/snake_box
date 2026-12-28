import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da374668c5)) (.fork (leaf 0xee19c23827) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17a2844e88d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023e440879)) (.fork (leaf 0x1722d452835) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61dc39833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x79072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2644a893) (leaf 0x125643274))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xbdd742e6)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d639c71863)) (.fork (leaf 0x13e2444788b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1722dc4c839) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b235c6a899)) (.fork (leaf 0xea1942a835) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x14227c1081f)) (.fork (leaf 0x15e29c4782f) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1722844c889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x121892)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21c434865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1be2844f897) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x2023846e8d1)) (.fork (leaf 0x19224444809) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762b45582b) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1ae2644b893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xce19431843) (leaf 0x11f80e)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844e891) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d239c718c7)) (.fork (leaf 0x11518f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xb4d62234)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021e43b839) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x20230440841)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd45a1246)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c6388f)) (.fork (leaf 0xd219c32829) (leaf 0x12681c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x12622c41803) (leaf 0x134838))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ee2e45b897) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea35462855)) (.fork (leaf 0x1e61cc31853) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x12620c09803)) (.fork (leaf 0x1622a453889) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2744c895) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11e80c)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4e821) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13783e))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x17e2ec5589b) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ee1dc39867) (leaf 0x103e00260))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xda1ac1682b)) (.fork (leaf 0x16e2d459893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1762744d893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xd0d9a244)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19623c45883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ba354668c5)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xea1cc32855) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x120810)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c436869) (leaf 0x12b826))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x4e01c)) (.fork (leaf 0x15629c51883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a228448889) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb8d6a236)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf61cc2d853)) (.fork (leaf 0x16a2cc52835) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xd7da8248)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be36c6789f)) (.fork (leaf 0x2022043c871) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2d44a835) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61cc31833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x640a813024043084)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1e23a473869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x126645274))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xbfd782ee)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a233c64851)) (.fork (leaf 0xda1ac3282d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x112a23)) (.fork (leaf 0x14227c4e899) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19e27c4788b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x1d239c728e3)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1b235c64859)) (.fork (leaf 0xf21dc39837) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xea1941a825)) (.fork (leaf 0x1622bc54831) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13e2744d893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xced96242)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21a432849) (leaf 0x12789e))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d639c728e3)) (.fork (leaf 0x11e23445883) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1be35c69897)) (.fork (leaf 0xf21d439835) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762bc5582b) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d638c5586b)) (.fork (leaf 0x16e27c4b893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd619431823) (leaf 0xc758723e)) (leaf 0x1151c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ae35469853)) (.fork (leaf 0x1de1bc2782f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x5)) (.fork (leaf 0x1c22844e821) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a224447889) (leaf 0x11f637270))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb6d66234)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021e42c839) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e638c69873)) (.fork (leaf 0x10d19b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xd5da4346)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c4784f)) (.fork (leaf 0xf21a433849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1141df)) (.fork (leaf 0x18624c41803) (leaf 0x110619430))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x17e2dc53837) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1322240c809)) (.fork (leaf 0x1762bc568ab) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x10218428821) (leaf 0xc357f2fc)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1c234466851)) (.fork (leaf 0xde1ac3382f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c48821) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3b472865)) (.fork (leaf 0x10d18f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xb2d5e2ba)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be36c6585b)) (.fork (leaf 0x10c177) (leaf 0x105603262))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x720dc1a833)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x114a27)) (.fork (leaf 0x1762744d81b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd259d338)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e27c4781f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822e45b839) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xf21d432835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc4782f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xcad8e240)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x5d03a)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16626c49883) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbbd702de)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021f43d875) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2744d81d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xd9dac248)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ce1dc33827) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba35469855)) (.fork (leaf 0xee1cc31853) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x10ca17) (leaf 0x610a212422843084)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1d239c728a9)) (.fork (leaf 0x16a2744a893) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x11d88a)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c2344678c9)) (.fork (leaf 0xe21b43582d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ee39c5b877)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x1722d454839) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1c23646b899)) (.fork (leaf 0x1ea1d432835) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xda19416825)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b22e44c889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xcdd94242)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 8 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21a432829) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x10f1f5)) (.fork (leaf 0x14227c4781f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x202384688a1)) (.fork (leaf 0x19226444809) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21d439865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762bc5588b) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc658523e)) (leaf 0x3883906a0c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde19c2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c470881)) (.fork (leaf 0x14227448821) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14224447889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb5d64234)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021e43a859) (leaf 0x10760740c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xde19c27847)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x140850))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xd55a3246)) (leaf 0x1d63346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 6 3 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de3446788f)) (.fork (leaf 0xe21a433849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fe37c6789f)) (.fork (leaf 0x18622c41803) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2dc53897) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x18620c21803)) (.fork (leaf 0x1d22a453889) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xc2d7e23c)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a233464851)) (.fork (leaf 0xfe1bc35867) (leaf 0x1298a2))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x110a1f)) (.fork (leaf 0x1822844f891) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d239462865)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xb1d5c2b6)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1dc33837) (leaf 0x131832))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1622b41882d)) (.fork (leaf 0x1762d4598a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de39c678af)) (.fork (leaf 0x1762744d88b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xd1d9c244)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 0 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61bc35863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d6394718a3)) (.fork (leaf 0x19a2744688b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1822e45b8a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ea1d439865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x4207c0e81b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1422644b889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xc9d8c240)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61d439863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x5702e)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13625c49883) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb9d6c236)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd219c32863)) (.fork (leaf 0x16a2cc4a835) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13a26c4681d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0xd8daa248)) (leaf 0x1ba344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21a433865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17a2744681d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be35c6789f)) (.fork (leaf 0x20220438861) (leaf 0x10e615266))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722dc53897) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b235462895)) (.fork (leaf 0x1e61ec39853) (leaf 0x12d82a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1111a7) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa25449815) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xc0d7a2f2)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e234467891)) (.fork (leaf 0xe21b43282d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1822844f89d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea39471865)) (.fork (leaf 0x15e27c4780f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1de3ac738e3)) (.fork (leaf 0x17a2ec5589b) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1dc39837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xde19c17827)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd219422825) (leaf 0x122814)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde1b43584b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13e26c4781f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ce394718c3)) (.fork (leaf 0x13623c45883) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfa1d439855) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd212423809) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe619431823) (leaf 0xc7d8830e)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x7)) (.fork (leaf 0x1151a1) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1de39c53867)) (.fork (leaf 0x16224446889) (leaf 0x139842))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xb7d68236)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xba16c2a853)) (.fork (leaf 0x17a2d4598a5) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422744d88d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x124818)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 15 1 4 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19e32c6384f)) (.fork (leaf 0xe21a432849) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x2023846f8d9)) (.fork (leaf 0x13224444809) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1de39c578a7)) (.fork (leaf 0x16e29c4b837) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x19222424809)) (.fork (leaf 0x1762b4558a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1de3b4758ab)) (.fork (leaf 0x13e2644b893) (leaf 0x13c848))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xc4581300)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e234466851)) (.fork (leaf 0xde1ac2782f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844e899) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x11218f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x11a804)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1021e43b869) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b627c4d893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x123816)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61ec35863) (leaf 0x128820))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1d639c718c3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1a233c668cb)) (.fork (leaf 0x1722dc54839) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1d432835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1de2bc5582f) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722644a889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd219431825) (leaf 0xcbd9031e)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61d439833) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x6704e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xbcd722e2)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1d239434865)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422744a88d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x12589a)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 7 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3346288d)) (.fork (leaf 0x1ce1dc33847) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1021fc3b85f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2e45a835) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2644a893) (leaf 0x125643484))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11d80a)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c66851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e639c718c3)) (.fork (leaf 0x15e27c4888f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1f22e45b839) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ea1d432855) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x7a0d416825)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b22844c889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xcd593242)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 8 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a432849) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x10e1f5)) (.fork (leaf 0x17e2844f88f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023846c8a1)) (.fork (leaf 0x15226444809) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x16e27c4c897) (leaf 0x12c651278))) (.fork (.fork (leaf 0xce19431823) (leaf 0x11f88e)) (leaf 0x3883906a0cc19031442044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023e470881)) (.fork (leaf 0x1c22844e891) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c718a7)) (.fork (leaf 0x12223c46889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb5563234)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021e43a869) (leaf 0x107607262))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xea1942a845)) (.fork (leaf 0x1762dc59833) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd4da2246)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1be3446788f)) (.fork (leaf 0x1d21a433865) (leaf 0x12689c))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be35c4f85f)) (.fork (leaf 0x14622c41803) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1be35c4f897)) (.fork (leaf 0x16e2cc53837) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61cc31833) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x14620c11803)) (.fork (leaf 0x1722a453889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x128649276))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11e88c)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc2782f) (leaf 0x129822))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x10ea1b)) (.fork (leaf 0x14227c4c821) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3a472865)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xb155b2b4)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b23544c859)) (.fork (leaf 0x1ee1dc39837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b62744d893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xd159b244)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1ac3184b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13e25c4781f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d6394718c3)) (.fork (leaf 0x15626c45883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1da394668c5)) (.fork (leaf 0x1722dc5a839) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xea1cc32835) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd212422809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x120890)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e635469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x4f01e)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13625449883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb956b236)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x20238440861)) (.fork (leaf 0x1ea2d459895) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2744d895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xd85a9248)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21a433865) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2744a81d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x2022043c841) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1da3345688d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e61ec39863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10d1a7) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16a25449815) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc05792f0)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c234467891)) (.fork (leaf 0xfa1b43582d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4e891) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da39471865)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x118629450))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x17a2ec598ab) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1dc39867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc48831) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3ac738af)) (.fork (leaf 0x17627c4e89b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xcf597242)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 93 [94, 89, 85] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d21a432829) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1be27c4d897) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e639c728e3)) (.fork (leaf 0x13623445883) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822e45b8b5) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1d439865) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xba1540e815)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe619431843) (leaf 0xc758730c)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x85)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1de39c638a7)) (.fork (leaf 0x14224446889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11b806)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62ec59893) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1e638c59873)) (.fork (leaf 0x1422744d895) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd65a5348)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19e32c6388f)) (.fork (leaf 0xf21a433829) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x116a2b)) (.fork (leaf 0x18628c41803) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2dc4b837) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x15222414809)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x10e1e9)) (.fork (leaf 0x115195) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xc3d802fe)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e234466891)) (.fork (leaf 0xfe1bc3582f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1822844e899) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ea39462865)) (.fork (leaf 0x11018f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xb355f2bc)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e43b875) (leaf 0x105e04262))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e62d459893) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023c4768e9)) (.fork (leaf 0x17627c4d893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd2d9e33a)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19a2744680d) (leaf 0x13683c))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21d42a835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1422644a889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xcb58f240)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635c698c3)) (.fork (leaf 0xea1cc31853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x6604c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a62cc49883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbc5712e0)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021f43d86d) (leaf 0x133836))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2e45a895) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x141852))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12581a)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 7 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ce19c23827) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2744a88d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x2022043f871) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2944a835) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61dc39863) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x2402803004003004)) (.fork (leaf 0x1ce2dc53827) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2744a893) (leaf 0x125e44486))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xbf57723a)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1b435865) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x1722d44c839) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c23646b859)) (.fork (leaf 0xf21dc39867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc56831) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xce595242)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d21e434865) (leaf 0x12781e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1161f5)) (.fork (leaf 0x17e2844f81f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1922a444809) (leaf 0x13583a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be3646b897)) (.fork (leaf 0xf21d439855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xde13c1780f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc6d8623e)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1bc2782f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x20238460881)) (.fork (leaf 0x1822844e821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ce38c638a7)) (.fork (leaf 0x16224447889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb6565234)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e434839) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62dc59893) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x1408d0))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xd5da4246)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3446784f)) (.fork (leaf 0xe21a433829) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x14624c41803) (leaf 0x110619268))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x12222408809)) (.fork (leaf 0x1d22e454889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1aa2744a815) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xc357f23c)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c234466891)) (.fork (leaf 0xde1ac3384f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1c22844f891) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xb255d2b8)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1762d459893) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd1d9c336)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822e45b899) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xea1cc2a835) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba16c0e81b)) (.fork (leaf 0x1de2c4578ab) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1722644b889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xca58d240)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61d439833) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x5b036)) (.fork (leaf 0x10e1a5) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16625c49883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xba56d236)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3546685d)) (.fork (leaf 0xf61cc3585b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xea1cc32863)) (.fork (leaf 0x1ea2d459835) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xd95ab248)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd219c32849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1be35c6785f)) (.fork (leaf 0x20220438841) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x17a2d44e895)) (.fork (leaf 0x1722dc53837) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235462855)) (.fork (leaf 0x1e61ec39833) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x11620c05803)) (.fork (leaf 0x1161a7) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1d239c64869)) (.fork (leaf 0x16a2744c895) (leaf 0x13b846))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xc157b2f4)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b43282d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e4748d9)) (.fork (leaf 0x1c22844f89d) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3a472865)) (.fork (leaf 0x19e27c4780f) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x17e2ec598ab) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1cc33837) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xde14427847) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13e2744d81b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x122894)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 4 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ce394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1722dc5a899) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1d439835) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xea1541a815)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xc8589310)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b635469893)) (.fork (leaf 0x1021c437831) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x87)) (.fork (leaf 0x14e29451883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce31c53867)) (.fork (leaf 0x1a224446889) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb8569236)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1ec3985b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc214427849) (leaf 0xea1cc2a853)) (.fork (leaf 0x16a2cc52895) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x124898)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21a432829) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x14227c4d897) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x2023846e8d9)) (.fork (leaf 0x15224444809) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62ec568ab) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x16e2644b893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xc4d82302)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233448851)) (.fork (leaf 0x1de1bc3584f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023fc70881)) (.fork (leaf 0x1422744c821) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x11318f) (leaf 0x138840))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb4561234)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021e43b859) (leaf 0x106605262))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762dc59893) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023c4748d1)) (.fork (leaf 0x17627c4d88b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x123896)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d639c718a3)) (.fork (leaf 0x10f18d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1f22e45b899) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1d42a835) (leaf 0x130830))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1422741081d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xda19431845) (leaf 0x121812)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e635c69853)) (.fork (leaf 0xf61dc39863) (leaf 0x12c828))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x6a054)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13a2644a893) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xbd5732e4)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023c440871)) (.fork (leaf 0x17a2e45a835) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17a2844e895) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xdb5af24a)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 3 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd161a28a76871f0f7457183de870b07cc10b437991061b9c2e9857c86a329dc3708a370e3d0d3e53e82eb15ca0b9a175c2eb14f90d363708a8086970e0c53e43498b6629da1a2c6e106290ce624d8a80862f0f641f0809d081e08520f7c8ad03de22ca18aca7714721c7a189c68104250c463dc88ac8613070453a43079286251410942f18c2e29c2177c8fd120a2a32170ca4714ed0b7e185830d04210b7630d8a7085b7134439242d78242048c10a42d590c6219c10942d386060bfc10842d186120c1c10842cf9e823d42128c2511af10b361288d76858b09446ba42bd84a235ca15cc2511ae108b61168c8a856f08b464442b5845a321a159c22d19090ac61168c82846b08d463e42af846a31ea156c23518f10aae11a8c76855308d463a42398472317a153c23918b90a4611c8c5a851f08e462c428d8472315a145c00b189d0a261218bf6850f090c5fa428584862fca13fc24317e109f60b48bd4847b08f45e24279847a2f0a11fc23f176d091e11f8bb484672e9c1238233173109ce1238b9484af28d44f642558f36260c3e74117822e29ca129cd8f0f7a3642128cd6d000235ba127c72b0e5a1cbc3988217049b215c42d8a8c849706f453a4245939629d40248a7c8483251c4a4821284772f345e7808b8b2e022c53f423998a6087462a423598e231cc118c68714ed08be6308ac718c508b663f8221190108ae2ec8a78821330fc61e8c11157e304a07ecc2701fa30a2005c00b1872309c614816b001608dc1218c3902122f9c5fb8c090016090c0b48c39021230ec60f8c211822304c6028bf504962f920b5cbfb157a2ff2084cc29184e2f745598bde80170934084824317f208dc5f5824117b608f45e5816b045a08bc11882350456002c7a78f4d16b5002e0058b68845708ac5bb423584722e02118c235171d08be1188b9e845b08b45d7416b84762ef2084c243046e05a411e823f181a303c5fd8bfd17ee2f9c5f48bdd17be2f5c5e28bb7021208cc1178b9717322e4c5c3816b170904265d38ba117460424122424d848608dc0b48c23184a3044609824918122fdc5f4824b97aa2f345568bce8493304c6088bfb15722ff2123c247170608645c24247845e2e1a122c62914e5090e5f6821f17dd08de0b4824117b105a61218245046e08cc1178ba917562e8c5cb8b9917262e1c0b48b84848b08fc5dc4243847a2f1a120c241047e08ec5dd4241847a2f2211fcbb100062eca11ecbbf04362f0211dc22d046e2eb2116c231045a2e72118c23504622e3211ac239046a2dfa11cc23904763d347a58b588477002c5b3423984562dd211bc22d04662e6a116c231045a2e2a118c23504622df211ac235046e3d2c7a48b56846f002c5b2423584562dca119c22d045e2e22116c231045a2dea118c23104663d247a38b548467002c5b1423184562dc2117c22d16f208bc1188f451e862d42118c00b16bd08be1158b6c845b08b41178f471e8a2d4a117c00b16c108b65b7822b94da2daa005ca6916b900260048b05001508a60048b030015089e0048b01001508960048aff0015088e0048af30015001e0048ae1001500160028a9d000d08860028a9b000d087e0028a99000d000e0028a97000d00060008a95000508760008a930005086e0008a91000508660008a8f0005085e5378a6b151108565368a69150d084e5358a6f150908465348a6d1505083e526800a841b292c00541fd924a002a0fdc923001507e648f800a83ef247400541f58f92001a0f9c7c7000d07c63e2800683df1f0400341ed8f7e001a0f5c7870005079634b800683c71a5400341e18d26001a0efc671000507662e2800683af170c00341a58b82001a0ccc5bf000d064e2dd8006831b16e4003418b8b6e001a0bfc5b5000d05f62bc800282f715d400141798ae2001a0bbc56f000d05d62b4800682e7159c00341718aca001a0b7c563000d05b6299800282d714ac00141698a52000a0b3c0070a4e00120b1c0070a4a00120afc0070a4600120a5c0070a4200120a3c0070a3e00120a2c0070a3a00120a1c0030a3600020a0c0030a32000209fc0030a2e000209dc0030a2a0002095c0030a22000208ec0090a16002a085c4fb0011041e27c8008820713a4004410189ca002207fc4e1001103ee26e800881d70e6400440e9872e0022072c3930011038e15c800481c30adc00240dd856a001206dc2b30009035e1588004819f0abc00240cb855a0012064c2ab000903161548004815f0a9c00240ad85220002055c28f000102a61468000814f0a2400440a5850e0022051c17f000902860be8004813f05ec002409d82f2001204dc177000902660ba8004812f05cc002409582e20012049c16f000902460a28000811f050c000407382820002037c13f000101b6056800480d702ac002406981520012033c0a70009018e052800480c3028c002405f8142001202ec09f0009016e04e800480b3026c002405780de000202ac06d0001014e033800080a3018c002404b80be001201dc05b000900ae02c800480530144002402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x52610e83a3029e052226fc30b09bd137610d85c909b911d6208847488e329c42e884708783086c1e0437984360de212ac00504a913fe36481db187e30f4329865109fe04e45384181844210440b081cb02aa060224fc1ab158606b224dca81093e2bc424d4497892e2a02250c4a1150115663938a768aaf1c8c53b45558e4a29da2a9c72114ed0c6618c8a7e8aa300043c7454f844a278227ec22909f903c60788a708a97184c53845498c2a29c22a3c75514f10a4e00082928a8b203c53d4543901a29ea2a0c21d02910c6e18d8a7e863b0c7453f4321864229fa18fc31f14fd14fe10d807081eb03d453840ef81de29c2079c0f314e100b610c802c8387070c53a453d84420602239c22508e506fe0df8a7480cb000c03242e585ca29f2299c80514f514c64038a7a8a5f08a452c452d901629ea176c2ed14f90b8e1718a7c8a5727d4540400980122972294c9ed1501149e4f98a808a4b27bc5404115822a29ca089c11314e5126624c8a808a2f19045394505843615f2148c64514e50a1631d8a72847f18fc539416b8012141205bc291016e311c6248c3f187a04240b580b7188e042461e8c3f189219446148c2d182e08fc5fd822b17f905ae5388129184e30b460b823f17f602f45fe40b78a2e0a146148c2702d60a1461385250a2e02dc11f8c1917fe09fc272823b04f2091c27d827317222a845c94525850a309c28b8a711826305c05b823e82d7304460b816b047d02de5fd80b717f9148e71b84611c71148653c8b250ea9147e5408a370dc2136a28ec0c1017e084228dccbf0d8e330208cc11914e513ee27d8ba4850b0a1461843a987523c5228cc3a91e25145e1428c32847708ec5e844e589ca2f8228aca7f0f3e23dc44b4513901229ea288ca7f06ee29ec3cf889e8a1f3bbc4e68ef0837b086c18181bc8a1b34443998d128a1738dc4618e388a13344439c8d128a0f241c5394503901a14ec01a8a708a030b4c1b9836689ff1b2c0ee821705d3001410a428b9aa608dc6a842878e3e29da141c35f156e0da20e2c1c514e909f650289ff151909261b6837d06d1090e53b85af062908e622e8187088508de53c823705061dd453a42378ef229ca11ac32d118629fa117c2e914f908b635786b1042505a635586a3042503f653b867d0e5a1c8a07cc86f10d6084a061cde505fa379a005c22f09fe08b411a823d18de08e4143827d001605a411b8243189e30f46288bfb049203e45fe8bfb187e30f45e68bcf018617ac53840f997aa2fa407e8bfd17f630fc61e8bdd17be03e430f8a7281fb2fdc5f28bf51816307c07e8c3484fb09f4602828b0212306a143c28b02120a1c60f8c370016314227fc4eb192d08be6548ca709fe08bc64c44ff847a31ac15782b7054f13ac64a423d854e13fc1428c37047a0a1c61044ff989a0a146188c271852312c61f8ac118790a1611e8c1d1836092411fc233180108f6119827d180d08ce14284ff0a0208f411f84fb0465140611d8bd289ff13945f144fb94fa13fc27d8a73174615345d044ff94ea2e8c0278ba089f72e840268ba2800f357c0038d6089f336740028d9e89eb29f46d582c31b590e2627a8a731ce20e2473944f59ce2244c73944b59dca11dc77343a987523c4425a8f0e87530ea454044ed9e6208a479942899e72002479d428784fa302c14484e5046e2f9a13ec28709da08ec13e44ed89ca2f9211dcbcd047629c40448bce89d732343598a7889d329d40e7803d0611139e68882671a2513965ee834917bd070661e8c3f0cca197c10b41bd80fa01c2049ca75037a024c0e044e3843e0852270c8f311de2a3226fc5850b12162c5388a7f09620dcc14c831888433b142108ec689bb21cc2c3857c89b72a044f68b4313e9136602c805d0405135e03680670405135659389ac893b127454044d3950228d449d89ec89a324cc49a8212899f1a8453c417f94e618fc0bf84cd8c96085a264c61914e112ee0a981cb035d12be207841104291116222844b1515129e53e82e905da2a944898a728923215442f8216890f29fc3cf88e510da281c243417f94e618fc0bf863a890f225c53f40ed810e03b2242cec5130e3b1a241c2031552081a23fc4c3053a256c1ed4477937629ea23ac155071d01360268a7c88e3161c309446f8fb6084a236c5cd11c10ea67878f110752283453f446b94f21dbc370875488c3233c464821688bf130418c4455872227b2223c93f127a084a220c7dd100d0b9e1738a7c887f331466d443d916e2c4c458411b823629ca1eac39f07a910ee45b8b15116910ce2bf83788863109c545442d94ea071c5668308883b28d4183897488373be41128efa88333b14763898f1322085a20bc76314f110561b18aed06bd104e7048e1e844739fc1118e8087d33c6c1f443fb8e5229da1faca790bae1d521f5ca7d08ba0b9a1d3c3a71e490fa61d38f2287770eec53f43e7930225fc54643e5946228a454643e38fbe201a1eac4b109410f2e3968728870b06641c28216878317242be438594f60e140fa8804877b12dc24e439994820e621ddc31d15c60c7a1c2c19907090ec676284131d8d0ea678784c31e210e9e78f82271e410e6e37586e904250e66341871e872321f41c8439783b2085a1cac6e70dca084a1a2c23106890e4e49d89ac872321ec10941c7838e29d20ebc1d7042d) (ReplayFast.packedGroup 6 0x1a3651c85af11591a2e75f85c10c721a267678ed107623ac475c4687810e19b2123cd110e7a344a119c5a9050d04261198109048d1a161678035047519fe6e18dd88cf732fc0e98cc08cf308542f680330355056e631815b18c119de7528eb88ceb1d0410b467388ee199a338c2a7056d19be6738cee8cdb0564100466b928e198a334cd110e82344a333c15907bd07862aa81e1050d198e3c985508cc30b0415d82108cbb383c70b465b9af60a746be42c99cc20b24731440d9af6173c6be440b881a102a0c6c8b7031a22b232bca390b5e090c0f085548cab1cac32a413d94ee1cb430c4139987e30f409c813d042919563988a8c8c9b38bc7224647870629ca322c0470bed0a9615282928c870dcc1b046419d523af4767463f8b5e29ca31ec383050518ee11a82148c7313ec27283a70aea0a9c1f482b68817102c545463786ca2b9c1b0463399de3412318c9b90a2507be2c4850483af29cc2d788b303de075c28b462f8e5e169c2aa417994e229ec29b85130c3605e458784c88c5b1614282462b83ca078c2ac423f85222c4c11f462994f626d43cf81778a6205dc2a246278a6e192c2644625896e1262311c4490471188653d8539137e14c230fc5ab0a09187653b86830b5e2904143461b82f205dc2a445a38b4629da28aca7f1436145205cc0b90176084230cc67d0ab1185e4d889ac898712c426141ab83562b140d846159642151a309c2710a8d18461d183a1042103b601880ec8c1f05340b285408c1b0534302c1830a810f2e53b867d0795180e3ca85508b47168c397860187f62c7c2aa45fd9306261410b408b811629c2261c4c30a4903b6538826d01d917e602e82148bef00c405d818500590f561ea8a808be71dbc53b45f1950212cc0f384988bdf0a64149427784ee151a1d9c3b5076608422f6c1cb039e08522f5c087063117a61d685e78962128a2ecc27108d50dee2ed850485930dec47b8a7e858f0b1c16482108b9f1e8453d45c98d3229e2041c0830b8f09940ff40f590aa29ea077ca7101ea2aac07745c5810203c22e1cea11d7515ee7508eb4857b3a4c73382bc8ae738f472845719c2638b22b7ce131c4d15b66f58e008ad736fc6ea42b99b7e376a145c28b057115a668b8d2a8acf345c69844b5896a34022b2cceb1a01158e6758d06886710cc66d428d851a32da2b0cc9d196d157e1468cb089f3327465844f5855615cc72942ab84f215c471f427984a615bc714425384a615b470a4253800e15ac7014007800e13e46f64007800e13d46eb400784a609e415580071b05094e1298dc084f3157c13c85691a85157e27685671a5913b627585651a3113ae25a85631a0512d625a856119d912d6219855f19b910ce15884eb198d0ac614682b119650a36154828d193d106e10d859f08650d161a48237068908ce119857a848f08cc616824709da3112154c233055212d461743a988360ea22bbc41b0aed13ee27d85768b833b0c76a45bf9d823b522decec31da516ee7608ed28b733a6c75745b79d363ab22dace5d059916ce71a8e4a8b6338cc72545a59c6a39222cece331c91166e7048e208b3337846fb45979bc637e22c9c2b51b95094669b82508b2334e4128458d9a1a348a2c5cd0f1a49160e6718cf68b03339467c400b8016334a2bec00b19a115ee61682a8846715ec1198c028af72ffc60c42899e520a2215bcf2705110abe7948f2c854f3c9c79640b7816e32ea139c0b71971002e05b800b197908f61398ca0816f15ec15382b7055e02dc11e8c6c8af709cc652457984e6328a144cf2b05110e9e78e83a687533c341d445779e160ea228ccf090a3115d6783851888373b8c20d44fb9dc2106a272cedd09f50e2676c84e4859b39bc16642c59cda0b12111ce6b04460e2473c422384463a1a2b9ce3b0ae338942b7ce110adb37fc2b5cde909f3374c27ac2531b790ad66c582b48567362415942ad9b0a0ab215ccd810555094e00382b909ea35fc1298d9289eb13e46d042b989ea36ba128cd4d04a10a3e6a4828e84ff351413f428b9a8209e2003c5690572001c69f828b1aa9001e0038d628ad334a42b3cd150acb33fc2b1cce90ac333642afccc309d732bc158c28d19350aa66218246851b13b427582b105523194620828c89d713ac64744ed985612d65ff8c1484772e4c11d42cf972208ea144c2cf051213b479b428985123cfa167c2cf096a13b479a44b585123cf220dc41b1dee12d4776441b88363c0227dc4fb1dea12d477544fb88363bfa272c4e51de612d477444e588363bf2166c2cd071239f2166c2231d150b1616283891cf50b161118e88857b0af41c48e76857b088c74242b5856a0af41298d9a857b13e46d442b589ea36da159c2b3056a094c6cc42b589f2369a159c4f51b690ab615682b304a6365a159c4f91b490ab627a8db285570aac15682531b290ab627c8da2855713d46d8425184a20aac1458d5c8557001c6b5428f859a0a3c1458d5a851f001c6b4427f858a09fc1458d5884ff001c6b34279857a09e41458d5684f3001c6b2427384e60ad405b8c69055909ce2758c92848f091c15982ab051e319a123c4eb192108ee13f84e5047609e4123827309f50e364898a73071a29f21a5c7df0fca0d2c1af451186e614422aec21b0b0615f22adc21b0b1a15f2114c22914b101c610d807900e1))) (q (ReplayFast.packedGroup 6 0x8ec0ad84f485670acc20682b51b991f061598dc88e230acc6e3422384461c42162ce5b058911a64e5846914e91a8600a86a08d6f05043e041ef827e07ba351c2bb05fe1a8a2f5ca7f098217aa059c0b30d6d195e32b8a768cd71f74335437b8dae16241bd460f8306183a281c50314f5177643c85dc8e77220439d474f88561d3a119c23314ed185630a8a788ac315e42b043798b0e16b41bc45c58b8a29c2368c6d10f9d1a163428a768fe71fcc3f8821283e326e40f847ef8f3e26d429847ed9472149a3f5c04705c51fa629b85428fcf1e7c50d88a08fcb05640ff47e18f3e29ea3ecce5905891f5e4a0893b09311a861d986a08fab219454047d392762a023e8c9830f6625d22f4c3ab075a08422f3c5e70bd20eac10847cf8b121e72115c38306d502f605e822b14e11f363cf8620823329cc08c8aa302350b2616485b68a9b0bdc3e18a8a85630ac4219843f0cf632aa096c12d0a1629fa027c04f0a9a29d23e5ce410f931c4472a82228f8f1b7c36e8212825b38dc1998e3880d3008400f8c3f187a04e40968a710ca229ca030c06100d11f163b78a728f8737943df8de68f8313443cb855085ef379c6f282f714f90bee17b82fb15151efe17d8a7c8ae715cc15e47bb9516114c0e883088f6b29e436f87b48f6f1fc4116446f8fc211ba3daca790a8e148411b876f14ea29cc024811480d301a410147b18bca178c223465f94f21da43ac8546825304a432f8a708c5b155458d85568ba71b442d6862c8b0b174c2c286d10f3903ce0798a7083df0b540f742c3858629f23d7c0dd04291eb61008063040d1c6653b8cfb0a1a341468d46c98982021c105464194e2304c38c45998b2634cc2cc828f08260acc2ce8dc7059237742db8df30b76381c27d8e1b074e38bc3648e4507d239642ba82c509ca1c3c32047a99d9e13920d9c033039e06ca3d3c2410fe215423d2c301096e128a076ca7106e629c405d80ec8f4729dc0b881e103ad0e661cc8a76862b29dc2d686e706291e8643a887904251e7643c85ad0a091e666888d130a121d0c546478f9a4233ec6824669848e19a410b44319d8a3b1c2108430872f07842aa8397116102c605880b304211d3e2148215131e1d3a3c6c70f1d511e2e22e824a8a5f1d7c4de852e890f021c24347898bca178c109478794fe0a6c3bf4785846215023c1c6e10f0328e44fc477f94fe0c84555831a8ef3036c10a47758ede0a1a1f5c04907d516560818a8a81171d742ca854a8113022404547738db2282c4fc47618dc228dc4fc475582a208023a7c003042d1d1e3dc85508e8b28244fc473b926e1c9239bc6bb042d1cd60248a728e5b29d40e18aa303891ca60a6872784da0802392c7db0c051c8e17c8a8a8de729e411b86f30c291c8610983070f721f6c2a8471d925628d44fc404b92561c72015c04b005606b238fc5210a8e08dc0e345b587ea16d411b830880b7045c02d81128e3b28d41c889f88c9315140bb86488c5329ec3cf89b50a8a18a4324c1f5042d17762ee861e83bb28dc29441db997e33040ed81dd0429133632484cc8137080404d8204824b04940938a8a809f013c53e471b80d201840ff471982120aa435c8c268e2f12dc18c468b94ea05840e581c28c7323c447c8a8c8b6b29e42eb85208a1f143c345423d82b632b453a8c990cf608f465a8cc8859f143c31c42c9859216d215ec2cf05920af21c4c50f0711088e16482228af3056c2bc428b881a0a2a156c40d055913b60ad823b09da34c2159c40d0565164e206859284e7056c139471582b608f2146c23b02b60a3205bc15b016d094e11d840d02b6094c71344b582b608ec25a44eb82b608ec2754279847610340ad8278800f08ec0ad840d000e38022afc23b02b6157a389c23b02b613b4695443382b608ec21942b182b608ec15842a982b608ec154410982b608ec08445838016160a2c0c00b0b0113ee28784fa8753143c1d445778a1e15da272c50f09c916e616785b88b6f0b3c2db42c585920b12166c2c91cbe0b32388c2cf1d2d1c3e1678e988e1b17442ea82128b9f23e429740f194e202d41b780f0853b173c14e8a7e8e1717442ea82408e131a9c53c4707842a12bc14d83da807706a401d81ae81e703cc54f80f08e0b21c443982128dff035c10a46f79a22099468946f595021b8451c85288de71b8453b46f194fe0dcc1dd4651987e194461e46ef94f22c84235468789821a1a376cdd11bea1b966ec86db9b72370a36acdf11b7215aa369c50f1d7e1a242e0857709ca1b3e1d3857507d21b22342c55316520a1a119c76f0dbe08ca32dc45d08d21f7c2bec9b51359002e0ad857d001619ec655400b84e6002a167ce8d12823a3a11dca7b04761a14538853b059d1036206865b14fd0b267318e610d960b2453d46cb8d3229c2364cf2f05111b1e28d8c988d8b05640d446c39ba2376235eca37127627e235dc7910f5a154235ccc3f025230f2317c62f14ed1ade02286a88d6b24c44fc46b39472291c25046a9806200b20b8c51702e20a12313cb0f0a9111663138a70807300bc01c802c888711642214673936a19ca1e0c5a907811a964d48528845326dc11446a385321a820f8c51303e214c2350c2a3052507b60fa81ed11611a6647d8a7a8d2f038c19982148d2b028410a46938462070a348ca77146e04f2347c2f30429) (q (ReplayFast.packedGroup 6 0x56422784bd07b1240e247847904011ebe35387ae89a313444d6453d84c214f2454c57d115226b247fcd33051d2126366875d0a8d20560ac88488f5f205453a405180a21eba435ccc90871167e6f7889c8abb167c2ae41bb94e606ac43581bb0372045c092842305ad23ee27c843e91ef079c0f4821091db07a433048a7914e3b1a102c7d91c8223b2101c20315860812479c1030a7923c621f8cf091df15f44d6847707b123b63e482b491cf10fc2b2451f8a3e2a0246fc51907d1236e37b8826909b21342b648d99b8a376246acdef113a385a179cde505e6379a469c671113923461f289f8919718940028668911f33c444748c98d4e29e2462c005038122d63c68f051169230613f8cf11a5e223e67d87191a0a223a45fce2b0f9522f650389f8917734bc13f407580ea14fa45ccc1114e229cc6138651096922d675e88af9d9e22b62728576826f04dc54548ab925215f2454c4771129229e214842b0429229629b8512914709ec08b48a18cfa26444b9489f91ca1f7c47040b3816a0e0c059889985be0d7a288c9b5143614542888589107606621bdc5ab06f5217e6dc80068ee724ec51a87728f2715ac2b645418f261d1a1e0c395078105460a8854090af1b7c402c5ad100920fe2e585d7113120ae29d871d91ea1e7c298440d87521464206470f83ce15ea36ac8650e3919c66e88dc51bb21b52004c911001119ae2c383c08c4b344442d8d128b332c4c148457b829a15022baca8106021892252c8650f7219aa01bc02f006d10be2178a7889432a0425284c7094110361d383e90ce10c167588eb90af50b3e2ba83e8857b0c1442f8598856b217c16742b190be0c1441542ab90ae20fc1584223860a215c41f822284770c1441f88570569056e182883f10ae1c3c15e840d0476056c1558e508da7217c369456d860a15b2276c83f10ae13b22cdc3050b35104e1828412851b20fc1464253860a20fc42b870f04a512d641f8857096913ae41f885709d509e61828857107e1c3c13c455f907e157a389c83f10ae1c4a219c83f10ae10ca084c83f021110fe42b843e8b07215c2c1400b90ae002c6718cf8874f217c1d343e990be0fa244ec3051c09226e42b8ce08873215c66f4437860a381a21ac4c509661492134c269039a06ba217ca7d086a10bc21c843704721a9c53a4037806e00b244cca7307060d7a1b0c36115760da244bc14f0a8122560ac84b307b11b3e28e835e800f215c182883f1ba2001a2bbc85f0aee1b3a449c857107e339c2768cfa911f34746738564911b087c248488b940e021c53f488990ae20fc2af867b087d221e12e8a8a8a3f24ec28f488581c6028c10a4871926215f2435c0a1013a06c2434c1591059217e78b8a431e310c166fd83051bf621a46fe430594fe0c146fe458190ae33842c0478f9a161e3a1f5c3eb14f9130e11b854685e312c454084c509862d3c29342dd85e22c2416e4647817a172c323841490b7099413082148d5b1ab40c48a7490af335424e8cd68dc72a0425883010931127653c86e314ed03d66f280f51bcd125e540849d092d20ce7208832909f1e3475e484d8ad6212e2b4828a909312cc1034847870602d41b14845870602d41b3484391622d14457484184261e842a847058e0a29fa320c8eb0d320da2154c83f0552190241fcbfb017a2ff241ec7111bb9199e224866690771f743f18212893b2bdc24e42a9855204243288c28907316bc45c483792ee2cec4bc461d94ee1dec30e4317842a0a6c18b483584fe346c69748338f923a92418c14f07b1019e18c80670641088e387822302b6103411d82ab1cad09fe387827e856b1c3c15a428b8e1e0a2a147c70f051d1646387859084a31c3c12840078e1e001a287c5cd11d62382167ceb10f9e3af428785c11d4a0b3c74e84851d9d010e0608043005912b625684fc81df29c401980ee8b331c3c67a858b1a12094432485988f0321dc3c0482f9bbe1bb2337c15708220f7a324cd1f0f1e14343374199833222344448648905b1304100482b8e1e3ac42b18d1b1a5e09fc6e18dd91bde381470b8e2b1c821f243e78ebd0b8215942b4828b0ad615b42b785731d4e3ae476884e507520e9c33883e90a320e242bdcecb1d9a121474e857a90533b1476389910cb1209e6f28de701861a3a38eca070e39209600282169047005c00882de904316842ae481f94fa0bb4552822e903b37942488de6903729f4232804905c520661168a78902f178c116481588ca29f2409ca8110fe14a2387cd3d04e234ea05bc70f016e204465a40b7816e3332408ccbf198232b456b8caa8cb33b143a78ec688d311a453e46438602190a329c6530cb2085a052c201014a080a014c0290361203e2d78170901b2a0416886249017176c2ef8212901329f4024838305c5201e0e881cd151520162c38504900722b45a088ae90032c8c4d647ff993215846648ccb0cf632ac27c47fd8706198420a416982d229d23fdc76f0b96145a188c87b06211fe63e4804f8a163902026c04f009a29ca3fbc683139625c23fac2450495188653d87950c4116e61038aaf041116de68882611a25162e2c58d0919f5152e472886d11c1064e2a481930a950b3616685b8855b0b342db427f84fe0ab2139c27319991c3e05b8cce8b731c3c2dc47cf8e1e3aaa27ac2231c7a395a15ac2bd081a) (ReplayFast.packedGroup 6 0x7bc2528a7d023a29cc6dc83831ba21ae46148a77148233ec72680bd0a163b5c4558485058617dc3568751050e349c1188713051619c42b5889d11b6387470c85a51c6239143ec82cd0b76244c456870f1d7a14040b487ce837712cc48983e1097a06ea15ec44712b106ee553891308a6119c539838304da02f43568751057a06ec143830b006208c43878210857b2a9c48984b302b2114c2338a73070609b405e86ad0ea206ec2aa828704621c3c330884501be03c40ff41699c1a1f242b88e40823b29dc2ed83570dba0df2059c46914f229ec04181ef094a05a44a780bd14fa29dc366835714e60e0c4af80b309563a747068db91ba230a408487ff08721dcc7828a4119f63934758850b19321c5405b889b0b023b5c35386af0ea229d41be862f027a349c23385d1103a04741b7812701e6046471180590cb20af2059c929016616244ac416988d229e453d808303de12944a78a7d14ee1b341ab8a731b7233ec64c8715016e1604286858d113630a408487ff087233d46848d1f0b22164c6e886b90ee63c145208e4d0a162bc4693816914ee1b340f788ab12520b0c4ac86af0ea2176c0bd83cb05b105a66998e9d051e1c446ee85970d5e0df40a085d102f6099c0b48c1301fa32b447d867b096a223c2b3856904fe0a2c3768671086e22742cd8e1d0b4a0b2453b86cd1dae1d44317881d0cf629dc2868cfb1c9a174460984b50ad20a2c2b5856d1c3238c472287d90f1a1b4c75287c91c82388c715437d888e247208eccfb19321c5405b858114ee226c61481090ffe10e46e88a7d0d9a290405e850b1dae1a9c3a88a750c5e04f45538453103a066408e84311c460af21abca771482176c3ba844712490b66539884506e614420f7c7b10bca178c357891c833329cc09288a31515020e53e8357154e020c49d8a81125224f44a08a7914f6253c2348a771482066453b8083127a29e436681ef04590666136889502b212cc23b83e1045a086c36f85ad0a0a156c10081e70cc217dc108837d05be0a4c15282d91162228414187df03310df649d8a8112520564259826d14ee16b436f855b0402079c10d8aa70cc217dc108894107c2141444a8477148211a457882a5116222844d3819883df04ac0f7435794ea1a9c53c426794ee1b7c2d6876d073108ce3408774841307a403c8200827330fc61e8911027102ce455851505860d8a041ca7914f6256404186df14ed020e2348a7914f612944b086b112b21a9c53a821b14fa114c2338aa70d5a253c041846914f229ec25289610d6225643538a7514fa2a9c4a786ad08ce114c1ab81ef0436259c1368af109de29dc52085ad0ab602cc1c1843502b2244c0ff88a9058617dc07882010aaa155c0f382370ede08c4108805b038e253414940b392b229dc2d68a4104da086c3538a75094a29f4539876f0aaa10d40ac891303fe22a4133825d05862a2c1b7837c810702cc53e8959016a29cc1bd826d0c3e02242d580bb04361ab43538a75094a29dc520876f04661554118843502b2244c0ff808311521c3c1308679058602e416f894a816707bc4b38963058609b453b8a410b5a156c4be834b0166211c0a681e706ea082410080f108f61e142ab497d8ab629dc539876f046608c413682c30bee1e8c1c6835f05be05340f3870f08f608024b1c6a712c629d24a6c29f0bd903c6133825d024a03c20f7c1ef0b5a29da1abc6a714ea02d4539861f016a29cc1bd826d011216ac1ab8af1043629f453b8a410ede08cc2aa8231086a056448981ff01061c3c1308679129602e2252ca81094a2534269437d86fa0d9a4b3caa708d21f7c4b1c9131151258653c8a7b14ee215c4ac495f86020dcc31b495b816a1f142a349598d5e1ac448e494f94f629e4538894f0ba2175422386af12391dd653b85af0ee9255e2598498929f29ec53c8a710d62253c223885714ed253e35886af14e2247442b8a76929b1bac116494b853e0a4a4a4c2d7022d25163b78170928702fc03ac08d00e90ad678282b4927f06140c1821092731c4c145493795e2211a499c42508460852453c8a71d8922b624289331d9e3c14456416994ea29dc520876d0d0605a434242b59c6239143ec82cd056a1f2472089359c4638aa499c39b0da913b6276827e8117022c538492f8a862cfc299492794ee290433e883703ca155a492c6811239236e42f856d0b6e236a491c4b3124317a424c4599920e227a0bfca73099a16640bf491f89620b443eb466d896619b248ec83b0a82084a48dc5e91129158e21f8562840b38ac722820488db1f7c483846c82d316b40b4440d89ca0e24206491989ca0fa23fbca410f7224f43fb477b94ee29042d7877b0d061a120d6c1af153e06b211ec23d0871245e3ff8438922b37c444e44d1936a1abc358883b09a1041e2e5876f10910406083810115151d9e4db87670b9d146661f813318790fa61d48389074e146415783e905110f861f08ac507b51dae3b585468957113c255837504ea13f2489c3ad0bd219842fb41378bae212209acc3d026a04da331c6af045a20ec33144e38442209a20ccec51d8e1064215842909c524460028652921f070442f48af9d7a1b4c2e08ea51d3a1214457490d8f9e3af2371c5e90dc50f761ee8af707ad242e4c8874e91f7326453a8cad0cf623ea484cdd90b3d03c60788a8a897b)))) (q (q (ReplayFast.packedGroup 6 0xdcc422410d8eea04340878231049526e64da8a7a80a3019c02883208fdb2a0443b87ed16961bd24d9c1dd14ed26c63de82e2934b29dc32a86cd0c01268671885b3059216ec27d8289059e13947678ebd0f1a1f644cfc9351c8d25f626284b70a5513564da84d4916721ac28d891685e722cc17988b091bf231c4668a8c90931e543a342478e32091c425481f84a615cc0ad850b1c1d170e4be88ba8713237c18285c310920e223a2c7bd0bdd0a7e72187c8808b1b643a2403f903e0b9c01f8045042a0a7c108499b94ea08542f680950e592666274899794ea17b410a81610e59246653881cb0bda0b5c429c08101e51c8643b872090a301ec0794769846e09da3abca790eae1da42a343059d623a9c75c83051da224621f1ca7b136a0f8a127c85310a2093a42ec57914ea32b465a885c932b33bc53b8d0b0c91018e03680630635264e16187df0829262e05e835e930f11240ac85ed030e06b24c1ca7304221474022805a930311dc4dc81ae897312e4451497d855215e465a886b111d15de27285768daf1b5c2824977950212cc1cf84988caf29dc3b786568e4f11a44bc46cb99fa24e2333c0790e4d168614d85ec88e329c447a8470873b0e74257866688e7168428242f985f211ca1bbc3770d95259e00682d100fa14fa31ac3490c6a044a3f2c75d0982021413887e483bb2a0437081dc835309c40ac81a892c71b842944961950221dc269446d91d621dc236495994e601243798383022d08a63b28a010451204e1808812807b29cc257840b007a09ec0978116929f0afc16e44ed982629c45398c290d72130a21fc2a90af232d443584f9087e223c67384ed19f5253624e8614851720ec145821290a71954429824e9267032c17248598a661f0e42c87c28e4f0564393488589ee2212347c2fd0d1d0df616a837c924b0b9c06282e292230a84204480d8462090a391c7bd05c51afe11b86be8b8f01fc2e341d7920e075a315c23112e9141e2018eb089cf23dc406416b850205aa0ebc17103ad129e6888d1309ce189412e82f50e4507960f283fb0c5510be024850685e71ef425340c38b3e10bc17980c30c4a212a15bc92d056d1f3653d88f50f9a29ea45cc7bd101122b653b87c70ee9039e07380df03fd1fb654086e10fd922a628e836683ab0754545409d813a07fa451c89b03fd036606c809a91430e341c187a290930ec476546d18bc61b420c8c1911091227604b80a10e591afe11886bf0495226e131825f0429224e0f3860e90bb19ec43547c390ba2a3235bcdb90b3e14043e186b6839305840e448878aa6155c5968a7680e307a40384885857e18f2142c04d00920a1242bc3070e8d120e53980931291063e0ab848301460f7a067c18f03ce05940a840af815e033c17246cf87061b3a424c18f0421211e49887828a4f149c5a78524907f346c14748258e7a209442d47ff90b62052099cc3f187a04cc3ff480582120aa4614810718251ffe034893302691fee4bd8b1f12ed08ce53b8a4104651fe66778cf119ce23ec3b683988e2729dc52087e30e2620ec3e387f88107020c53c886310ce08b22a4ca710a6e192c2a4408b94e2175404547f9846629ca3f0c5cb0731047e0928a8b04f6047a300c60114ed1e9e2d785548f2f006c00c801d0cf11e166088a7114e6309c45c86510e6b212c28684c283bf0e540ef82428e33130c25a850d109514c63f085308e2720ec1a5821d0a391b8e38683988dbb209c10f881c8d8b385c2a6859e8d8709b436242af8cd2000c3124289855e0a222ccc5e10b311ade252884a829b05343064135826a30fa0dbce41058905360a681b7035d091e12381c08d4702d411546a18f823772340ce430589138e271881c87f72c541fd42e1946a0b841de46718a3a08aa32cc85b03fd10be6e28db90a01020e2178082856f1e5c3a342a7854e0ada329c7191175191e61f86531879022e53888f50a6a022a2fbc57515f20ef22cdc10909f1164e6f984308b23388c2b743bd86020ef2041ca7d0106119453c86a714e916067538eb91da213941d482af0512237c1c483b11d9515a66dc85008acf15c43fc455b9c62391228ac6c30b3d144651f80088a030ae448a8dd10ad50fa676583e88987339c67d893884d709ac20544a9898e12a424d44ab8ba2215a252cd111a26139c443447b9d8a261c76343c1828204ac1e04443827605043d342b38b220aca128c251056510e62c88592874f09442c942af874e0aba153c3a7054d10de21b859a886b10dc70e4431886e386a139c273113502de05b889a851f34d41474425999610e2078c0f114e1108e3718a80826f04dc53c43cb817a20fa1d0c84914f10e664248a7886af219c40242dd8bae191a16cca7d071a241c39a82e6857b1fec539428b82761ada13fc0110d41099e1ce81870892110a083c10714f107be27784aa83770b74538417d817a130a0bdc3a10d4505a6036888480cb00cc09181cf007a0192041ca790d62020a08ec423084a0b5a059c3730a29020e53d8a79057a11a453c8a7b010607bc252894f14fa04745398db919321c5405b8581113602cc6738cf30b1633ec6848a77185204243ff84390c9216442c98dd10d722904758821b028205f42e8817b04ce304c53a8cad11f619ec553888f1a6a224c147827f0e22370c6ee882f0b2e10dc2cd81bb0cf6) (q (ReplayFast.packedGroup 6 0x38e4711843d104a119c23284a50561028637385db028204ac335848f092a0b0c141863d071a16ac43e80a08dcf29e411687dd14f51a5e53b85af114119ae3ef8a7a8c4f1a7c53c45438dce19aa278ca41107113264bf854e88c31184001869688bf29fc03e845e86570c7418d8377053a150a192c32b064a201a25fc4bf04de0dc4278431f8c4e1322080c319063e03a4080473d8e7a29da376cdd10dd90ee64de824a876f0ee41db851c87ef0fdc50f4a218b2e36e438846ed8f821bb226ac2c309aa29ea50fc3f905c51bb66ee86ec91bf241c3ef850f0d5e237a50ec4690611286650c823d0d4e29e23f7c7ef14f5286e091803301ed28663b18a788f4f28e43d340c5901203141734a1594fa0e0c4f7451b94ea32ac28d8a0c9367265447f4441936a1e54220482b8fba08a2354ca7b0d5200b44158a7091830ddc31b478b830e1e2a44cc469135911c653d8a710a721d8c3e684711075009e3ac876515190096013802490831ee44204893936618ea30fc61f1c6d0ed61da88928a7b072c0a9853c8b2f165c6e88ddc801f003c6138109122e230446488fa801f003c6148109122e230447d86a714f1182e255837c8bbb0e0c05a8898801f003c60982a9122e230447d849d0c39003e53e8a15047a230447d82a9182229dc53c800f14ea286450a823d118223ec1548c1114ee29e43b785cb14ea12742a3860b0bba000432288f68bbb17741164a198c8a23dc16f80150002280453f84ab0459285624e861c89f30aa427c4a1386022802508c49d0a8d283e27784f31515003e007801711ed2266330864511310f361e483cd0359276e52189da87ab0c041ea49e384661e82281c9e30a0518f616187df0c7a29f2506ccb510d5282e69388fe9183349c4604a018cc226ea4fbc0210046007425889d2890f02242434975946a21944fc497392ea2d344b941f194f614e40f849f594f21dbc2a349f39a12347a4f8c5191195009601282e288a30afc228443f995a29d464c843e87cb0f9454689fb13f118ae3ef88aa8c1f183c315857a8b1f1d742c749ef94fa0a8c40d49db84621dd2176c79b0a89069653985af0ede06920ebca730ede16bc0eb41a593b6241c0d282ec93db29dc3b785af03c1261633e8985125225d24f5ca750092252e53a816508ca092a46fc6b10f410a5614a894a90a714d438e47f5842611bc42947779c6e0ca471c471d8e3a29ea228c2c308a1193e539864f1202145a11fc23f14e5002651d8777138e0022292c52515011e8e23487f48c3f237c71c443f8cf610fa056c0ad004e08422c7c58f037517ce43e861e814317cc3d140978142025c0e249e994ee1b843ba49e7839606aa14bc2971295186653b873d0c311d56259875488a322ac53d42bd94e60e342d782bc84b7226c12d889b04b2114212dc45104b608524f2c69f14f1278e599851293c317042c049df995a09cc42e8cf50f1e29dc67886ef11f524f670b84e30b3d062e2ac818b050d21b62038eb088170e7c20583de8a4f131426084b314fe21b4293469b927a15020e3c85d0d36245a0e2ca75038a2a9c0e349dd8d3e29e23f8c93d0fe226b24edca730b5e241c3b785e10a2d1c1604480870e0a141208ec11d02491496498852493b3148c001863a91cb0e443c148538f4208a2292ca090a4911d61b9885288b711d434a445188a2116c545453194f6239429847a394ee0e5451c87a293af1f242c8c5911c85275624e86d90d0d22f651c8865126222f24e9c39f0d2b0854257869493a308c414340cd818e033418c48a981ae038c1eb485394e20b5c42982148a8b29ec45485448d0f09b434349b182aa072c0d64967807208424abca810722134a290c5210a8e29d411b80490312092a48ec957150109ce1398cbf016e1c5464c8ad519811c4e3ee871281df1044077407b80f629c201fc03f14f921864308a7a8ff3245c3fc45c385aa2472135c26b14e510ce21985c292b708b453c40c3818629f2371c6e314f1248e4918a8090af050442b492d817a256a47cc12b045921260f4896683531d8c0d44229925a21220f2c8f90451078e0f181e4819f0ed406743bd877a2a022fbc5f7150116062c083048ee71a9c53c44a989522a022a0c8630a8114ae43287728a4b2a042958b470a4918b63168a76904b0b0c4d843fb94ee0fec2ac4635846e18d2391c38d0e45191616086448efb1d044124767940a1d9a288c77d0a2112ae43384aa86f7219c1bd44439102110a31dc63b1c6d22ce459885c88ab04ec0a18a81146a115230bc9c10c2d23462f681ac80770f7c01d81ae84fb09f446844738afe11ca162c2c51c82390c2858e0f0add258e4b18a8093670884291498391ee26ca176c171042d0bae53e82eb154e0bb2293c527150122de51a88b6881f2a0447b857484eb0a741f0426b8706260a077ca71081e0b5c077827504d5273e15f89ba939b0e9431149c980fa0c6a4e2c37106da201a34ac29b07c118ee71c812d0c7500ee01d86948dff08b453c45c594fa0afc37f40ef81de171425746ff88ba202227eca730706012402d44f189e213f203dca7f06e601ec4e180f3063a01ac37f49c394fe0dcc03d831891532c2429640298bda0854014830890c3085c24888a48b3321842cc47e18fc229e2361c3831151069e13681590d862b3c0d349bf8d7e26f656781be9377) (ReplayFast.packedGroup 6 0x2f43a987510d4e1ab434f822d0d5e071c47d8c9901d20df453d40e994e629d4024887b0f72349c27b84ef09e611e4245848d0706388c53f8e0f14f620ec41586bb0e8e0a741f0810d06760c8403380e8821b0aa42bc80b719ea33c43c7800b0b1623fc1598a73070636e43888597082629d46568e4d06c60ddc1b683e11d3a29ec33d8a7300923b5c1c18c2902b222544778477089a11a425281331ba20b9c404843307e61bb42188e2f0b660b246dc84331b86376453d8cfb096a1adc70b8e2b133e1f640b48861021a18bc67340e981c629d45398a77070a085400183970692169c08d821701d200f40b4ca7703c619f44b9411d801a29c42e8811d10f608b208ec00d14e217442ea83070bae172c5398383017a08b408e8001092a0d7c1608982823b1d4c51a800d14e217442ea83070ea2175c2e580bd14e61a9c53a8049045a1ee435689f9098a0e0c08e822d0f72198c53d411d94fe105418082c3058229ec35d874704520a740ac811d14fe13140de807d06920c6c300839711621c0c001823510b6080a08ec6610bd2183430783e104620d441fd818b06921c0c4858061023503be14d88a90635003600684f714fa0afc1d286a70c4629d2022c087096e06d2006ca7d0a6629cc49d800d146a02f42a780490d5e1a7c3a9816d0ea21ab41c889f9098a0114077838303de244c0b48a1312be06b4180814f091e13cc2268591112e08c418a828704260d24182811d023105a62998c29021215e405b869f122e33d435388fb19e21e3c005858b1a4e23fc15980ef1b721c442cb8a7b0a9e01147268e9d12761abc0b68cad0cf6326476b8e2314fe3834285852b0b86104c2ce8ce7111e174416488bb182613b46e1882f0a0210c470b8e2f1c56391472087d90f921e347528ebf0b820e242b9856f193232b433d8a730d7230a46e8856b11b633ea077c0450d5e05b41c8869f0d5a1a9c3a887530a9e14cc49d800d146a02f42f185d70f6e1e241ed87b908860a7449d89f9098a22440b480ef14e6012448940ef87c216ac539893b01c610f4071804912760e3419b838b070222dc0c6891901de0ccc485897312f608c423481c2887b118423489ad08ee10f408c862f08ca25ec02f890a88c3038c539889d05ae0464348834908c222c22d5c3010efd0f6e53f85c314f505a6343826d02b2021c24984950f2e0f6c0ff81690efd011649d8a350ea61abc0b6839113f213142998a73001a1b54022888b14fe06d450985e30f6e1e241148a7a836b079c39441ad94e601244898a1312be060c0a78511091e225c0d681b509f9036639a86ca81a30b5c06880d88a9f1a9c53a45338a6629ea1b1c367091a0d8a299c5df0bb61abc109837d107629fc182830106e60a742f5400d8a6629fc00a800d096623dc2a745a18b6e2762299c5a10a66086c05e82c30f6e190a2d0c93b14ee1b842d0852b12ea13142d145a1843616842f285ab001a004c16884b1053a270a2d5c3050459168e00a800d11ee199a2d0c533017a257c53e4591858626ec53e457f925e29ea2a7c52b0ccd14ce23c848f0cce14ac23c848d043629ec29986af107514ce0b689c3053a086c182822c8a23053c0c188310b4206b21b2c4ef06e20d9226ec0690a320ba40e043899d3a3a9434484e507520e2414444a380c2136408c447d86ee235c1b2443d93620b5a1c2c89d0856104423487fa823b047423f404f8ae2013a1b4ca7310162512182c1430722215a175ce0f0ae21642158ca7101722142152ca770d9a1dbc2d1429394f620ec318425b94ea201c0c3872c844b21fc5404173896e13dc1d784a2828324546e8856a821b3ac442f856f1c861f243e78ebd0b820c142b9881f1c6e38e4467881c814329ec373887d014230a40848579016e002c24a866b0586123c5398383131629e424e863d14e2279448b8cf50b161b9c1a580c114ee1fe43c78d2711fe0acc00787c10b2e1bb421b88c914ea19ec02488fb195a33ec64c8c1106c20ddc6e88b3f1c9a124c23e84730b5a174c35983570a0a339c53f8e0f011223dc2b2824906e210c44f78db91d62370c49d8dd90186385c71885b3133e1f641668295028209c42ff8607187e24e42b588db0ae2043414e80a90a660b8c1758469124e1242086c2a50636388c45883330ade233446384e31c861f243e78ebd0b8205cc4e3810c82e729d42f68db90112339c33d8cad19f6249c4b883850462000c312821502b6054c18281ff1dae096c0c3872c828329fc4648a750586268c14c818914fe0a54152831b116225c419982310bda1c7a086c9c1004d0286373887d14f21b9c2ed849d0e1229d40508a7113ca003c6938c110552277c47f86ed14ee16a426e8e0f0862079c65682730016071c67a858b05661f042cb843711f633c40c489ab1dae268c4d3866b091e1254249847d078215fc53c8a7708d6181c3048089058629fc1248cfb020e339c2b28e0f0eca197c3b78a751ba22cfc6938e4d0cae1444359878304861a5c2aa820f04620da41af83711b72370c6ec80c31c2e38c42d9899f0fb20b340a0810d0d9e043c2338173038a1ef405489c511620cc418d417385260bac14e8858828336e440e86b30c0e17fc3048e0f14f21dbc6e88b3f1a4e193c1488027009a08940a0808914fe0e140b981750a66153c14e895106360f84199874e8283))) (q (ReplayFast.packedGroup 6 0xc047078e4d13761f646dc82bb059a1e4c02787c90ad63ac434584c1018a0ac40c1801d101d0e5e05a852506020dcc53b86af0d9a24a44af86a308a229ec30b8469138e08a41cb86b10f1208b43d0872f11fa1592410c68b05ca2234347481d88261692408c68b056311d41b985ed05ae060c1588210901f01ec50047e1993208f408482a90eda1f84614416d8b3605b427c47e18fc2304a403c8470d5e201635883908307060c0b2872c8fd31fa453e468583860c2411882370d091fe62b587c905d61fe43db87928ff30bac7208793028a224a3f4c7170a490816711820485f3113417c471194e6012423289f70e2226623bfc0690a32274a18fca710a6e0c7a13bc6cd0ede09da1e1c3c3077e23422e1c5c30869145667d8a770ad21fa4271851488eb008400f801914e202d423a4665987e199461e4133931e070436e813281eb33ec53b88d30b3e03d438c815f0efd1fbe40589f48fd301a438c431f8cca0c7a3edc66112cd156624181c3046e08c42a386fd0ab11f16234898113591f06689873d1a21059e01180210c1905160a281470c1d058e0b181670c1d1ede00c801b0c19149654086d90a491e8e6dc8dc2857336e42b482b908691e2e09e863501f91d363a688e0872f23a41cb477f80d2138a2e4c5e113e913264e089af099112d647884b50abe32642e48cac8c6318c4539476b8d9a24b2397ca77148216b432a85c08dcf0d242e0453b94ee1b342d3872f0a7505d636686af0dcd05be0ba816e8e9f03e444f47298f362572360c04d04621b040e145ab853a16aa392c72516661ca232bc8eb1181023654084d310fa1d3a03bca7314fe023403b865707751d860a08e168adb32d42b6413d94ee290409e4753845a04ec373474f950224ec22a822c8e5305d43f4472582ea229238bc2bf09ee2732388ca7302f613f44a5851c81c7038c1f047098d5e255a11cc2bf04711afe53983830cc202fc35f4705853a151235fc05502250e1e47583118fbe08d207ac59f11a603d435f41f78f7207dc188406b80d60eea053c0a7141d05ae265838702d51bb6350843087fb370c2e9424b87fa101412546e79412012a365c639072d00f653984af026200f2363c0690c191afe0e087188ba714bc2e943db82520f6a203c585058d0ffe1ff840707711ade53986350731150e782800d1e0503be0778a7e850b24ac14244ff8a8613fa34dc86513f113fe6558a75184e29c460886510abe13fa102ca7f1c1a142c70b82048d2f39144cf812d127910c637284308d23339c2c8466f8996131c54543178cde0c5a33ec0870e2d19ae41d87ee8ccf0d5472645f18566339c4ca44eb9b8613aa1afca8106be17c4476891c88932a0447b85f6858f084c3d087b90e4906ce13681590892061c0d94267858e099a2c1c58314fd195e035811883ef07dc45846499b8a0ae2296c771074105be0b7852c8c871f3c75e89e08c7b0224101404f809e0baa318c76f101d0276051809c8c5b1e4c46784e28b83155431680e90aad13fe4788cc1197e29cc61384ff0b81183e40e8a7a8c1b209c53e4609950221ec37a45df8b8610da2eac5cb0eb21daa193ca7f100e2714193831c8a370aa428d8c988a8732ac2a145d38862170e6e88dd8845f08bc57382e48b8323c436384b48a77155435f8886802f29f400b80150cc228521ebc5ed03360a6c07083d6884b14ec53d42a9855221ac212881109f10ee61dc8a748b570bec2a245978d3e29e22c8c56309aa153a2c7ce2f0b660b244cf8e2b13421f647628ec70ad626443e489d91c81160e1b985ea8af329cc61386510abd15b633d886a8ad71f3c457456591c62382217c67b11cd0a1650388650ec10406057810083eb10bc14241f383e607d429645218a421f142a3456189f2239a2a7ccfb11cd0dbe1b781988213042443584251022166a2a1c337196a109428d8c990b3505b6614816d18250d462c1835087cb24ac1f2428d866e0a32218cdf5086110d66fa8434886f37d421b45338f82165a297c7c11bbd140e388859689d71c446ef428f9a3a0a3a26acd1d117509ce1398cf2816f02dc67944c5816e33d2005c0b700150aae1558564896b0aac67842a98552158223cc2a90af104260848560805300a453a446182561c12158c015056104364e5810c88871f7c2c84441857e135221ec78b14e90fce2818a7a87b7163c53842bd87060af21cbca170a5d071e0e38a808293060c0a4438b90ce2082182c13b06090e262208a7a870321cc2a1431f863e29c2192c7dd0d350ade09d88f884a3218c15b4235920e1e8447041bf9a4e0aa42bc80b714e630a40d686b9116608d412888ff064a06fc15585c9193108a63ed8875045106fe6568a7514e630a435c888882d3349c656827314ee33ec0b4880504a221740df437790fa174a1a8c58b136609420dfc1bf11fd0cde0848578864b33d4678878e856729dc67d850d13e508d60058cf50b15078e1c886f4838f24ec0ee41bf99ea342432441ad94e630a435c828c831b0b5c07b418b94f205b63b787e082d333ec53b800b0b1a162c2868ce719e505260b28148826715b438c856a81b313ac06c400d801a29f208ec0131091031653f85ed05360314192833b06410436122846914ea06fc56787a281d329d411b8231137d003608e800d14e2175c2e585d10baa0c1c60882a9146a) (q (ReplayFast.packedGroup 6 0x19ec07f865307fa16941648dc30c8a0e0c295839f024201ec60980d3043a0b7c1af412194e602d44af8e0d0e2e3b5c7828e4d1d3a15a470b8e311c8a1f643c686d31d4a1f247208e231c5501e6090856900f6304c069821d05be01e2090ce4d1c1a104c1fe85a50592385c718820480f7349c53b8cfb0e321a9c656406585ea0192038c64508ca29cc0248db9073e29dc05a83fd1c1a12c40bd83b500f623dc5098733067201c452186e681ff23c42cd8773195901e6539838305060aec05a86370c8a07bc0248a7704da0564259835f11ee17a424b80790a7e082c1a4873301fe1704229846706dd041653b8a410f15034e15b860a807b29ec01e40b385360f0a01ec04f14fa29fc01e869f0c8a36e438b8ed719321c5433d8d2706020dcc7078e4d1d3a29dc67d877b016629fc53e803d14ee1b343b785af0c021ccc322817b00f502ce0698a770d9a1dbc2d7860104661ac47828543127602ca069c6cd0ede16bc08387e1148232b40b48eb1027a180460984c50eea05b439982b3046223c447f86530a060ff46e1841301a6041418089bb057601ea082ce17184e06242b4867b193229fc38c8139039614f41e6867c81a726847628ec70856034a059c8e50dfa27d203dc26d02b223dc364403d809e29fc1808a7d14e60e0c02f80b512be349c2798c29066e002c6dc88851dae26ec16082bb06ca01242218e0f1d3a29dc67d850d0d9a16341d38a410d3e32643f0867b098a0acc47f8503082601ec3b982b7195a166c478865307fa02cc53e8a7f14e602d44af8a7700f61dcc180804f0706017c279836509620e7c232803d12761b6408286a714ee14ac53f86d90eba00342a38377046e062435787530e210416269845510fa256a01ec9f7007a17b411b81830732284c0c485f50bf6270c4cb829d00ca0bf42bf403d82f62a044fb84b1060211945398049070613f4089811707721c442f6803d02c224fc4e98055026204bc19c82f90cdd02ce75881890d5e02cc782854312761d9c1bb83910cbe14b435b861712b607dc13e40b39b72370c6e88dd914fe0c041b98e0f1c9a09b433e815911ee1b243cb829b1136229c10a89a104b21b1203dce0f14fa29cc6dc8a7f016a257c6938a770a1a30a419b800b19f616341d383010886221434f87e1098a0acc47f8503082619ec64c8a410d9a013c1c1805f09e63b5c1b289bb00921ae42588c13096a194c1fe81011d62062435786a70d6232b438c80b31e0a150c49d848b11ca041423482cb0726019423b89b10a2201ec509410580be29cc05a80c50ab202bc071c0e30f0d02ce6e88db91b86383c72688d31c2e38c42d98e230165040618089bb05820aec024846513ee0624353881080bf29cc05a8a7f0242020408c805f0de1034e711858e809f034c0278a770d5e12ac53d89b51076214c30540d381a604043ef8a7a820329f42928a7f0602034c161804f137629cc0838a7681a7013c4948a7b0d5e1ac4069840714ed034e027875d01a61dac53b40d394fa149453f895f0fd21494279804f14f61abc0b88189115611a43538a7d14fe0c041b98a77020a29045398383009229dc08383a10d6e08dc3428117090607340e880d3020105c62fa85fb07121c32082c04f0eba29dc36689f481fb0a3443540b39b72383c2b48e171c56267c3ec82cd0ff1013e357804f01660dec07e883b14f503f61bd8251045902ce0278a770d5e149453980fd14fa041405940fd809e29f453980490fd206b453d88ab08d2271c53d825114ee1abc52086cd03121ac4116853b05aa16242d680fd0b821cc439584e10c521f9a082c6d10fe502ce1618a7b0fc620ec16a85890166033649b8844809f041402787df14f5013e53f804f020a29f41618525060226ec0ba8a7b14ee1b342d7876f0c021dac37c86fd0ebe1d6c138852514fe0c043958a4113da0a940048929136a05c41278901134a0f9c264895d0312074c26081ab053a03320bac04f0a4a29fc1808105058629f44dd8a770d9a16bc3b78601148227b4152837306ce0e3453d81718d5e1b3449489b50fba1fbc1b486fd0df217f43948216820b29dc366804f0b5e1dbc3008a4113da0a943f480090d5e06b40828a770d621b342d7876f0c02002448385e10b9208d44f1875f0df61b5c32a822d03f206fa082c105016a02f43b5875f0caa24040b88517042e07f40fd87b304aa29ea082ca7b02ea013c2928a7f14ee1b3453e8a410eea08c41808373137611440868105010e03ca0bacc271c9a383c60984790cf6013c3bd8cad196a21ac26282b30fd2349c47f816914ee277464c816d11e2194c29984130d6205d478286cd0b5e1dbc3008a7d148227b4152860f0eea33ec4948ed7136a22ac6e8896d12ca1bb47588db91b86145470b8e31133e16cc3ec82cd0ad61f2417587930e32191c3cd87030e0225720dfc7b909e106b649489af138226b2027c52514fe0c04539804f088629ea027cc1308f219ec0d6886b098a0acc53986b91852383c53b8cfb14fa06fc353869f1a4e12d46568c9911fe194c38c87a30a6614bc2ef85d314f61fa4494852514fe01241cb86a7070611d405a83731c1e29dc3578a411dae22ac6e888d308d206243588dd91c2e14ec0ba8e3109c63c142d98697009e0d6416389250b5a2464342404f9ba213cc27780490706191453f8475016a) (ReplayFast.packedGroup 6 0x7ce419807681c707ec3e580e2834b0a24486836e82ab36e453d85691c2e38ac12a87d9059a16ec0fd82a703f21394767890d0f960a7c71c812d0c5a15ba071c90d06f502ce74e83a880ef3a7413e403d92660f72001ca7b14ee000c01e86d1064a08b2035c96f1005000e53f803d00ee017c53d83010166000c1d683ab06e602e403588eb0b961abc15b8310816700f453f805f00061a7c53e8301031202cc53f84b10c8a270c2f44077807a017c00180e314fa29cc02483ab075a02c453f83730602244c1c1807681e7385c027c3cd1d8a3b1c215804e81c7000c01e805f14fe12c434f8301031202cc4e185e90c8a29f2040c68906cd017e54086d912c1013e12882c91c5609543ec884f0b7e0f340fd8ec7051226440fc89d9059d000e53e8a77000600f4366871712c1000e01e8a7700061dbc2f08a7d0b5e07d452086cd0aaa27b43bd890714fe013c53d84c112c20c040718155007a29fc0278a7b14ee1b34001823300be13044b0830101c611d401e80030bc229dc0c486cd12c229fc02784c10d3e020453e8a7b0fbe1dec2f6821504ea21e42c280f282ab06943d98155072e21e443a822c82ab1ecc34f803d0bc209dc0c480810fbe16bc4838a410bda085434281ab02aa11a401a89810fe207cc116887909e1017e15b81988007017c01e8a7d000629dc43b8717038d017e53f803d0006013c53b86cd10ee0bc45398a7d038e0e0c180838501c6017c2f64385807a29f453d8a77000606245398877038e00341c186cd0d7a27fc502893b0d4e1f7c30b8049148202d41c288eb0d6e23841e4872b05dd000e5408a7d0e2e000a13ac6a70d62111c13a43c9910e1804118823703890496232868a800700f434f8a7f009e29f453d87df150212c4539804914ee1b341c180b50602017c07180030bae0adc2c286a70312111c13a81248007013c34f8a7f150212c418080e314e629dc3668a7d0706012405a810500be00f453d87df148206241c288dd0bca178c3d886a704ea085416b8003022e08dc40b862f0e6d09d64d88477135a1abc2348183113a09d21c2c04f14fe0c0453e8a730706017c34f84b101c617b405a80490d9a0494353803d0d5e1ac43d08a7f009e29f453d87df096203cc116844703061ee414e838507c1049616b86790ed2045a079c69f136211340aa8a7f060207bc05a864506e612c40248a410d9a00f410d879d0b5a07dc26f86850de203cc18c821108ce04941e4815d11e5038e53f829b01c501ae0358a7e810300f42f0827703121e5a035c08100d603ca0e4c5ed03920852203c941073e1bd21cbca7f06e60e5a163c205058d0e5e1cb843a85f33a74128856f05920a7c1d4427d84fa1a2427281f905f20a221f3c67b14190ca674e8e2b04aa1f64194884f1d4a16fc3e581fb1c720a9c1ebc8cf03f220a43d443d58e320ff46e185691c2e0f3219bc1fb066d0f361288e2b059209541e140fd8cf603f21e1c5bb0fb222d21d4cea506510e5e53f808106660eea1c3c1fb06f73b3c19bc337054d0dbe3d481f886d33b3c1b3c289066f13940fc43299d3a09f434484e503f20a9c17cc3a905d716fc14683b11d610b3e3e584e51d4a1a22165cea504f9075671b8e390c760cc419481d4858f0a2476784e503f9088e13c8e4304450ace72084f485631f3c2de42a58f9e3afa146c78d0b7909f63c68ebe84ab38c472342519c5e16c2005c00b0b19082e005858a840b3c0c27d41fd9e060b3a0fdcf0509f507e678282ce83ef022428241e3904229f20e9c7bb14e906fe55b836e8347068c1eb41998b9a0e1a0c1c841042505d62908a7882e31abc53c416d89ce2a020b5c1e3150105a609f8460827b05b453c4139830629d2098c52d14f104be1ea8a8082431c9453d410189e605aa07fc67d14fd034e3578a7880f713fc53940798baa29e2038c6a714f1019622584be807b00f454086d909a621f449d8455045900f6032803d06f629ec192822c80cb29ec01e8a77064a0194255822c80cb01c47588cfb18520cdc0058a770a1a16346dc869f1932042426282b3087229cc53e8d2711fe140c35c867b01fe194c6e1852f0bbe013c38b8ed7007a14ac782850b1c9a3a74609807b0ad20ae42d282c901a6013c74e8e4d19f630a419b800b14ee14342c68db90d3e326408484c5056610e45398a7d1a4e23fc28186b90cf603fc3298dc30a5e177c01e850b182601ec15c85a5059201c4758807909e61c5c76b838303de14ac78280b508ea01942dd85771d9e3af43c687d91c8a388c71740d39c1a385c7188e450fb215ac3e48e411c4638aa032ca7300923b147638421114e109c032819880e300f41928a7700e212ac1164071809e3a747268cfb18520cdc0058a770a1a16346dc869f1932042426282b3087229cc53e8d2711fe140c35c867b01fe194c6e1852f0bbe00f428586cd00f22bc429580710b4a0b2438b8ed71e0a304c03d85690202383470b8e311c8a1f643c686d31d4a1f247208e231c5501e66dc8c2914e61ae453b869f1932042433d8a7d01fe349c3298dc319f60cdc005850d0b1a1314159843911fe140c02787171dae191401e852b1e0a290436680b50a163a744af8079009e3a747268a73016a29f44af8e0d19f630a419b800b14ee14342c68db90d3e326408484c5056610e469388ff0a06104c01e850b0d72))))) (q (q (q (ReplayFast.packedGroup 6 0x23f4177861f0f32089c2d281b7026a1534156884f04f20acc711823a80c339343ec884f1c4609442b7840d055a0a7c247836f040e15cc71b87770b29014653d8a7914e20144255832504590146538842114e629e453d800d00ba01447268c1114fa1a9c6568dd11b7211e467380b7185215b44ca8d2711fe20f433d89e5193233bc27c85910252112c21c8503084e3b5c0248eb11d3a383c0308e0f14fe29c42108a7314f229ec01d800d00ba01447268a7d0706012408983491ba236e449d8d270cf6339c6148c1108f21a9c656856d19de1b844f28c9909f216446e18dd9016e265447f883d0252112c21c8503084e11342278ed71d623a740cf84830d621abc18487dd134608b41c8846701ea249c2398e170c1e20a40ad40618792073c0e588a70c76036470b855b0fb209f47118e2a80a3003453e893b08ee1a9c1c184b30dc228dc02488eb0fbe21dc3c0861711c21abc4d684830d62241447e846907920c1c24b80930bda0d4c19e80af0642014406482e480bb1c5c53e403b94f200ec0e3893b0c1221f4116403b94e6030405f8a7b14fa29e405e838314e201c40ac8421009212cc38b803b00c212cc06080bd0dc2056411b817d0c261eb447b8495000208b41ab805c80c3018c47b806100020a6453f84ab0459018648d818914e60e0c081893b04e2120c05087dd045a136403087b482071c6c02c8114807710840c48a73018202fc2f484b314f21b8453880bd0cbe2794038893b14f6056451b842114fa0124081891b07be036c2f6803b0442127c309817d0e3e10943b88309046211a44bc890b1312263431c819280c71364030811480bb29fc14c80630fc9016602e805903fd040e53d8a7914e2040c25583250459040e1ad844d14fa10841aa87171dae12cc7268dd11b72349c33d8ce714e201c44f2823d19de32b46088c9909f216446e18dd908f202dc4ca88ff0d4204a422583a70a66109c5398a7b02b230a47588e9d14fe383c1f4827b19f603d41bc8e170ae209543ec884f1c4609442b7840d05920a7c247836f040e15cc71b87770206283a1f4ce0f06b629ec53e842106aa1c5c76b8e4d182229e40388cad1ba2349c23c8ce7016e02f44f2823d132a23fc33d8cef193213e42c886a10252112c6dc83a70a66109c539804918523ac474e8e230792073c0e588a701b218ec70b82ce879324ec370815907d202843f187dd045a1abc336839108e90d6e226844f14fa10841aa87171dae39346e88db91a4e19ec6738a7914e201c437080bd13ca08f46778cad1822326427c85911b86376423c80b7132a23fc350812908960e9c2998427127629ec53980491d623a74138819f02fa1ac435783090906182c1c88467107629fc70784731052138c2cf8e1702b50d5653c86e112c210840c48a7b0fbe29c453c86e10a4e108405e865f14e624ec0ac8a3708de185c1ad834306aa0304252869b0a96280c4fe82ee86b729e453d87df127629c421080bd0dc211bc30b865f146e0d6c34d854b140627f4177435b94e629c42108a7914f611bc53f893b0dc2149c06080bf0bd20d6c3ef861711d629f405e838313ca01c40ac8a37009221dc3c188e1120a23f41e480c1017e17a43ef807112761b840ac8a3704e205f435886af0906246c1c7829d05320a6c390851d0bda106c38783091216122a1e4c49708d226b447784770791129653f8067010a0a641dd88f709ad125e53e8049124a22e42f681c30b6a08c4013820d12e5122e1188726890711dc0cf8a1d135911be38b8a7c87d31f1418442cf8ab60b3a111ce9d182229c4128856f055a1a0403b8ea504460f74159415b985229cc6738c1114e229dc67d83790ae209543ec884f04fa0f743bb8e23094a09440ad822307d1112e05b820a81e73ac474e86ed01e50ae60268924844309c43b181ae825330a45398ce71b72370c6ec82b90b86130c06c859f187e30f411081290c1d0706280859f01b2070426143799852112c539430786f20c1c109846f0a8103666dc8dc31bb2036223ac5ad03ed0be671583290ab60be2230c36d06d511561c1851d0829114e24e877481b303642b4444b848e001a06cc59f0d8e0362003cce7182229c43c9800702c608842db890e838308840b181c082bf057c27143299d6238dc096850b0cba0ca20afc15f0381001e673879302ce1edc3068625000d10c62c9843102ce1edc312883488771fdc30e86ab0729103674e82510ade0b2414f85bf1d4a0dbc3448eb90ae6103471b8e39025a3b2c4678828858f16943e582c9058d001e0348006885730442bc8a70884f1b6c2ef424799ce304427c88e7048e29c2210c42114f103e607c855c88431a9c53a44118a9e0a3a11dc23b06dd10262c385f2858f3a9416343e985920dba1b4c66513e1091e123814b06d1095e495825687bb14643328892858f0a9415882c6879b070415543c9853600ea1d4ca7f0606117a1cbc591106a157c1c2c5190c490dee3e085a086df16fc2c0436999ce212c4f880d886cf11e428d43378746119430886610fd50c460018a7885f31f6442785a50f960b2475285bf1d723b4419b428d851a3a940fd82a506d10bc60b0841108110b3e71581b704fb213c76784e50b4a1f2c1648ea505623ae41f441f38ab615c43ec81f284ef156c0db82f884eb3b5c27241f5896224820d2c1fb0349) (q (ReplayFast.packedGroup 6 0x2242f987130c2e18e422c877d039e01044c088990385001e6138dd10f0a001a08ac47919ce112c6dc83a7016e0aa44ca88ff1442104c6e8883d19de3b5c7588e9d19f61a9c6828cad086213e412888e7059203bc70b82f8822709bc22783710959042624e89f514ed03be6e884d50cfe030a064cd111a2614243348743049902ce23c8ce7016e26544f9838501f901d66738c29021233bc67d8d0514ee304423c80b7132a29cc538883f051e0da4155403b99ce30a40848cef1a0a29cc608803b106a135400286250a320aaa01cca81017e030447b892280571a9c34f8cad193200aa009ca7714f629e45388013064a12ac116402b9d3a304423c8ce708960e9c05b8c290212265447f8a21082633bc67d8d051ba220f421885a5059229dc53984f9048e0de42c880b2802729e470780130d4e32b2009cce7185201d464c810919de33ec6e8802b1502004c6938db9182211e405b899511fe112c1d38a21082629dc210867b0072393427b8ed714e613e4123859111a6388c07940b391a638640f940758d3e29e201cc42114f229ec0158a8100261a7c0ac835d068229c42eb8db915e229f453983830966012453b86a7007232b453f8e0f00ea13f4042803d046e0eec1388a1109ad01d66738c29193204246778cfb1a0a37440158a810026349c6088479016e265447f883d0862112c1d38a21082629dc210867b09ee3b5c53984f906f2091c2c888d31c2e15c412a8e231d623a74128856f055a1a0442780770b7e3a940fd82b3051238dc1eb8e38802729e45388a7b00260c9453b84ab045900e619284ab0459004e6dc8a7b19ce30a40898c99021233bc0158a810842349c53e87171dae19ec53c8c111c1e03bc53e802b15020324539838314f629fc4c9830114f212cc00982bb05820cf447b84230fae086c1d4829d0d621abc0c14013819236e42108013030a00e4608847919ce02dc6148113193204240158a8114e610846938351132a23fc5108e0f0826374441e8cef14fa1c5c76b867b14f229dc67d8d0508621a9c65684f906f2091c059859111a618ec4498e191c4616dc0a2857104aa088a009ca79182211e467380b71852044c64c810900562a0453984211a4e0d444ca88ff1442383c2098a7d0e2e03241c18a7b14fe264c1808dd11b7220f46778ed70cf612cc08a8013043607a403a81bd00fa247c1708a7719f60d2471186a71a0a32b421886b10d5e08b427c8379048e1e840c1879103d61644469829d1162386418d88cf065a15c42718255055e088a08aca7114f2175c608847919ce02dc6148113193204240158a8114e610846938351132a23fc5108e0f082629f438b8a7f060236e476b867b09663ac46e88e9d0bd207d453b8cfb081e1274464800f148200042f78299195a1bb471187bd06f2091c128856f11a6386435886af045a15c43d084730f3a16b412a808911620ab4340831b109e0ccc2df8829070d03be72686a7195a388c07740b3982211e467380b7185204241a8899511fe28842098dd1107a33bc67d8d050862169453b802b14e63ac474e84f906f2091c2c888d31c3215c42ad81b7055a213c05985bf056607ec14481f909ca3b3c453841900d21bdc0a28278819329e45388a7b019229dc19284ab045903266dc8a7b084229cc060802b022602fc53b8a810bd229e405e8d2714fa1c5c76b867b193212cc53f8e0f060207d4207849d1192003c0008299195a388c0648e4d06860c64044879d0459044e34f8a78820729dc3e184910e7e169c30040ef89f21644064ce9d182211e4673844b074e02dc6148109132a23fc51084131ba21bb412882c91b86376467d8a77005629f4538837901ea38642b8832904ed0166673805880c701a41ee85190c9a229c1e1406195020b4408e892280bb370c48480f280b3158c208403b821233bc6088a711a0a20d426a87c1079900ae53b8a790056071c43d887d045900ae01d8a790dc205642108a7d14e60124259800d070600ac0c48420805700ac02d8051846e184c01ec71b00b2046a015c05114fa29cc53d8a79001a10841c184b30dc205640248a71005608dc2a386b10d5e08840d4860b037217b453f80af034600f2015ca7114f629e401584ab064a08b2015cce71852108453e8a73009219ec53c8a7b14e200ec006805d0d4e349c37089e51932304423c8cad0ada33bc27c8591019205640288383022e00ac4538113069237446dc80b7132a23fc41e8129089610e4281842704d23b5c49d84b3146e3ac474e8a7f1c1e018c49d86e1146e29fc409865f0d4e29f41c188eb0fbe21dc3c0861711c2241447e806108d226b44db82ef041a20dc3fd82310f72071411685ed03ee03ba030ca7f14fa012418484970bda0cf403040639026385c726836500c6388c16740c99ba236e46e18dd9195a29ec53e8c1114e203d2031ce371c721ddc31d83310126119c0e9406191520a6c1904051985230445388a73084229e453d800d14fa24ec693867b19ce11e402e86a7195a15b467786e113ca326427c85911ba236e46e18dd900a203d467d83791c321abc35882370c26151c13d8281016e265447f883d0252112c21c8503084e197c226844f1dae12cc0ac8eb11d3a182c1c88a7f1c1e15c412a806114e21abc53d86b10c16383c3b28cfb1dae36e47588c1111d61f7c3a68617120a) (ReplayFast.packedGroup 6 0x1084015801114f21ab453e84650082006400e85ed011208dc53f817b00b601d453b86e100e2070c1188242811301c4184407594fa01042328a730a3a1a9c35887db085a070c10d8a77045a09041a2811d0c11016e0b28071038500ae015801114fa10845388a7900b60364608847919ce112c6dc8a710842004453f802b14f629e402d8d27074e2a041cf84c11c1e374474e80b7095e0c5c1ce89d313ee113476b85b702c2060429e8259113629dc67d876f13e623fc510883d0826388c2d78075141e1a7c17b87771932164c2ce82a90c9a33bc1568d05106a370c6ec859f1c2e38ac0db80770112029c75240d994fe29dc3b78a81060205ec04285cb0982119407584ef09e6036424e88c911ee28440c480470fca099413183fb064e1a4a075ca7f15020c040bd8085073e1304232840f12ee044c09784a1008e061424e88c90996276c19381c281b32a0427984ef14fe0c040ac8085073e130425484d7014a0c741b68a0f089a102a053ce4d0f9501d6540830112ee04bc24e82da80b729c40158a7914fe016c2e58a770dc21dbc23587e504ca1e9a02dca7f0022108453c802b0d621abc53b876f0dc212bc26085af14720e444e88555080e14f434a405194fe29f410a82a1124a08bc16182c10cc21a3c06e82d300fa0caa015c02b1502108453e8a73009230a453f84c11c1e004423283b11ba23a74608847919ce112c5388db914f2005c1c18051046e349c53b8cfb0d3e1a9c1d386e1193232b40c481590cf601d401d868b06f2288437680d90826385c2b8825501e63b5c02d8159150229dc370828114fe13041d88e9d0a3a05f41d181390e0e04b404287e5036e098c03682c7138a199c18e405b821204b401e81b704e20b1c1fa8e4c80a329f45398383084201240088465014e016c07580510429042653e838300921194075899681e71abc35889a902d501460b0805081d729fc2608a7d08ca008c150829b0d2a08bc19b80dd06062722053ca73002e29f402484650a3a0594028c071077100ae53c810901e63b5c53f8011084229f45398e0f08ca29c453d8db90cf627dc693801700a2393405381e9119224fc015812d132d029e2108a73002229fc5388a7d01e629e453d8109073e0e0c1808051076a005c28e835f014e09ec7268e0f1b72349c33d81591dae130425484a308b6113450787770055029e1da8a73002e147453e838313ee0e7c02484c108ca13f4053845b03920b9c0ca893f0d7e01f44344051876a29cc53e80170a3a0e0c2328101009227dc0ac839f0982175c3ef805109de0d641a7881b014e08dc13d80eb093a23240c48613007a265a028c3b514e614741c1804908ca17dc224849d11920614028899681d71304254849b05f60fb41f086730e09029e539838313ee0e7c02484c109fa045c34a845b01d60604226889b014d046e2578911042904265388421002229fc53c8a73098229f40ac89f70236123c2468109010a135c18e8335067e128a084c4650d4e042208dca7d08ca29cc4fb83b50236175c05e87fd060207a44a180710211046e53e846514e601244fb83b502b213041c180170a3a29dc37080710212014602884fc82131ab44cb40f388421c5c53e40158a921164138813a802721f41e0401194ee004453d8a7114f212ac192822c8023383c6e88cfb19ce304453880151502004453c80130d3e32641548cef1a0a349c6dc8479016e265447f844b074e288420984210cf613dc76b8a7b011239340848cad09f2239c2c880ef1c4603ca084c6a714f1022653c85cb11d61f7c48388e110ea21e41164015802229ec53c8015127629c400985cb14ee1b843b785d9146e197c35886af12ae123c40a866d0c32022400485af11ca0e442f98555045a20ec10787410d76185c31c8459042d00560088a7909ee046c53b401194f629c453c8a770d621abc3058db9002200545408d2719f6339c5388013084229f453c85cb021228646778d0514ee1dbc4a6867b193230444648cad09f2239c077847908960e9c05b899511fe28840078dc30a5e109c35786b114f637447078e2303321c5c7268ed701e5005653d801314e2050c53c801514ed050e0088a7b002629f42108a7114fe29e424e8a350b9624ec409800908da29dc119876f13ea046c2d786b103ce07a405084930e2e15541c888e50cc2185c10780271202193c346874508a904ee044866c802329ec5388a7900220c9453b84ab045904563e38232802329f40088a81084229c40098a7b0e2e19ec53c81451932349c0ad81430276066408a415b94fa004c53d801114e2108453c81451a4e326454087170cf604543ef815a822b383c6088e4d1c4604520adc9070a1e21e411641458d3e29e2008ca7b002629c40088a79064a172c358822d0736102200ac325070208b2008c01114f2005208dc6e101f71ac43844015927629dc0ee860910fa08b2008ca7f002629ec53e8a7914e2172c18084c1146a108453b89e90b5e1b843b782310d061554236811b002a004415d83ab05320a542f38249097a0f8444a81590bb2062407d844d102a1eb412e885b0bda2a2c0208467038504d66dc8a7b1ba229f467385731c6e38e4096832d119e076c271837b103d046e0048a710b9624ec1808a35084229dc21d89e90b5e1b843b782310aaa056438b85d90312205441687390e86))) (q (ReplayFast.packedGroup 6 0x158c7268ed70aea0c0425b84851d6233ec01d80c31c1e212c2188109078a27240fa408f99f6030c071838d0c62349c3488427011e052a071cdb91ba2304423c8ce7016e1e3c2158059107a112c21c85030ac63934539876f14e2172c00884851d6229ec32082e3023a349c3de869101de26146e184270b86148c32680e31c56385c70c8e0f01d2001a0a5cce70ac637446dc869101de10c46e18e1704a238ac12a80e302ca38da08accfb14e61dbc53885cb002212146dc8a7b0fba1f8c3e3803b0a8e383c3b18e171932156c0038114828f29e453d8a71004e29cc2e588eb0fbe1abc3588234822729e438b8052811f02b4707406192d61ee445640538d4e29d2013ca7914f629c40138a7f09560c941164027828615d41808027002229ec4da8a7914e2058c1618451011e195c0568c1108f2339c2258db90226349c1d380b714f6004453c8143028e052c3538cad07ce265447f85031c1e104c01381631c46374441e8cef19f63414218825105760b0476b8e4d0aea0c0425b867b14e2172c2428eb102be326427c869111ce370c0778e17075a0f1401c8015124638ac030805304aa0c6c0b280e2815b1c7429a803a811f02fc08780ad011e04320b2c1550a461f0442541638286051c1808383082a02fc06081f482bf29c42e58a7b0a721d8c1c489f5056e1f1a0a5c383057e057a0a3ca7914f600443ef8a7111d6009c2e589070452238443c822c822729e43538a74804f304423c8ce7089636e40a58d27074e19ec6148143002229e405b8a7102c63b5c3538dd1195a0f9c677899511fe140c0138e4d028e29c40088a790286052c0b180271c9a36e46e88d27182211e467380b70d4e32b41f3899511fe20f422583a70a0633bc76b867b18520e0c2428eb1096e0c042ba8e2302ca0b0c1608cfb1a0a016c6e1842702d6374400884851d6236e46088a710a161f3464c801d06f204a470c811282d7383c0b583fd017a11f412881f5078a04bc029831b02aa091c64c869d0c421c320b5cc1108f2339c2258db90296349c1d380b714f6004453c81630d4e32b41f3899511fe140c6e8883d0cf633bc024814302ca11442348cfb1a0a016c2138dc305760b041618e230aea0c0425b8a71004e393476b8a41185212147588e0f07fa09440ac81f5078a00e410d812f00a6195c1a48203063608040aa8271048e326429c869d03e20a4c0cb81a10c361cb4184813b046208dc2a9414794fe38342858413007e326427c869107fa051c2d28e17056905960a1830114e2004453c814b02c6009c1c18415017e030449140e9993200fe34e8470804f29ec49486a7148201241c189b511d6175c3ef865b0c5608a435781ad138e1ac411687c70f42182c10d85ad11c211cc0fb8a7f11fa12dc2ba82030b821cf43a1826104ca009c2a3817501d2023c3e8866110c200fa0b1c7170295057e2ba83b70829052e53c86a714e9050e0088eb114f236e453d8c1108f2339c22580b714e20a1453f8e0f02863b5c3538dd114ea32b433d83e719de265421c8e23029629cc613842b0ca21a7c236843f00b232647268dc307fa140c41e85df04a2349c67d815b94e229cc3288c271ba236e46088147000e385c2b8856f04aa1a0414f8135059a190a0a5ca7b14f20044370800d029617642d786af0d620e44415822d03ee19b20a5ca71002229ec53c800d0dc2050c3538a750cbe051472682851c1e36e4608847919ce112c05b8cad07ce265421c8d2711fe140c2098e231ba220f433d8cef13ca326427c8563086209443488ed714fe3ac407541479b72370c6ec8ce71822070453840eb985237446dc8dc31bb229ec6088a7119f603d41bc8e170ae215bc12a8681053e0b3448680eb06dd05160f288eb0fbe18ac43b81ad138e238447e83e4828701c438b8a7482771cf433a4139827229d2090c12114e904e622e8049087a0a0412d412f817e06f202dcc2914e6339c6088a71072e164402d88348243073c02081c2823b051c0a5812102fd03f615f8249088a08e203dca7114e619446138c1119de03f403d41158ae2038a089ce2b0ab6038a084c25102a9038e3ec85a5059a16ec07140f3872a0e4423940eb8ae60f7409a40d98b9627d2061c42b085d02ce375887d0a51029e3d38a76814b0c941164089889a0f641ef80db083e085202dc05b0abd01d61bf846080d330a45398c1108f2339c05b8a71132a27cc05980fd00b71f04462403b94ee0c9408a860a805f073c53e804914f6119427481c304f610041f78809045e0f8433982c30b5500465388a7914f629dc00886b10d5e182a015c4af0056085200ecdd11b7200ec6e18dd91852339c60880c3003a01a4155402b815e0f8200ecce718220aa46778d051b7229ec53e8a7101de167c155816302bd00462108a7d0056010453f84c10022119402d8a81073e05ec0ac83b5003a061449f88f702da01f424d84ef09e620b40528195071e102c1f68088803b29f402d8a81084201d4008802b003200742f6815914fe29e40bd8a770082119453880a70b961dbc06c849d11ee184c01740d9950229fc53c839f0982126c35384050385029e008805b150229fc53e8421076a00ac0bd839f14f60104260846514e229cc28e87db03d2126c20183f1045e20241f0867305fa0b0c382408985ea08ba017c02f036101d634f8a7880b7) (q (ReplayFast.packedGroup 6 0x341402d842714e6012453b8a411d623b5c538869f135a1abc64c84690d62182c0948e0f004a016472688eb0bae1e8447083590fea0b6439186df130a11cc032c49105da218202cca7714e6388c07540538192213201dca7500920e0c0ac84ef09e62bc425b833b05821984252812f018a0444184402780e229d45388a7b0022004c27b8a7700e232b467d8c1108f2339c2258db91a4e0e9c76b8a7915e212dc05b867b076a11941f38cef132a341447f8503004e1b8451c88bd1c1e104c01d8a77004e29e453886b10d5e0e4437085af14f6172c2ec8011105608b40fb866c807729cc02d838300920ff4012803b05861f7c3ee87e31012249472680651c463264075886d001a0624357822d024a04841c885ad03ee085402c85c08077005c28e8049070629dc51c86e108ca29ec4da86af0d5a1ac41c8803b14f61e5430180530a8900ee116870d043616b40fb86610fb6170401d820280b30994101403b924a216a013c071182211e4673844b1b72004c69383a719f6009c03488ff0a0619ec65683e719de341402d8dc30a5e177c53980490706119453b84f71dae29e457884b714f629c46e8803b05861f7c3ee88091c9a388c02c850707ee0ce202cc065193204a401280eb1c1e12ac116403b876a009c5398a77002629e4578801114e21abc3568059002629cc02483b5002e14741c1846509de13cc57884b7073e056424d84a3018a00ea038c6a714f1019634f8a7880b31ac43568a7b136a1e7c25582d50a8a198c029c7bd00b100ee202872c804f29e43538a7114f629e435886af0332393435680270076383a013cc1108f2339c2258db90026349c1d380b714e229e434f8c990552265447f850319de19ec65684f90b22370c29785df19f6341447380ef0b8600943288465076a13dc76b84b70022385c01383830092005c09280470fb20b34242839f1c46126c71580510c761f2c15881fb051207e42728ecf121a141c125881b0222014a02cc46500922024092822f0cc2250c3474053825e1982028c51d09d21f6c088812e808f24d412a402799f6339c60882a919de34146dc84f911ce03bc70b847908960e9c05b899511fe140c2c88dc30a5e177c2e1802514ee004461380070ae209543ec82cd090a388c2b7829f026a0ac475381fb054a0202012ce2304a100562d287cb05920a32009ca7d002629c453d8a7f002229e400a8a77004e25dc187830b061a12ac4da8053076a119416f893f0cc2086402380510d520d1c01287bd0d5e0a2a029ca790d4e29d2028ca7b14fe12ac3ee822c809b29fc2558a7b0d5e20ea013ca7f0dc222f2009ca7d002a17dc538801114f201c453a8a770dc2014c539876f0312172c1da8a7b0f5e12dc4da8a390b5e029c4e8812100260b0c330821b00fa08b4101879500ca1df2009ca71002229e400a85f7004e29dc370805314e61dbc53d8243126226d403d8a71002229e400a85f7004e01c453a8a770dc2014c539876f031229ec3d78a390b5e274409080a7117a1a7c3288c11184e10fc2e585d9076a32b476b84b70fba388c0288db9182211e4673844b016e0f9c4ca843919de19ec21580590a06374441e8dc30bbe29dc3708011117a383c1fe825114f61f745398a7108da39343b785af14721a7c64c85cb19f6349c37f89f502b621f40098507114217fc02682e280a31e944fa822d043621f400981f70766228430382030136011c132805080f725b44d6406582de192c148404d809a08fa029c07114ea0ed43d78301096e1abc3588a7b002e14741a58657009229dc2fb86e1126226d451c88e5072227ec0298661043601f40de822d04060d243ca85510b8205dc3d5813a80a729dc51c8a7b002e14741a5865700920e0c37081e5136a0f2c3678809069e197c47087bd120a1cec3e188190a8a144c2d681f70f3614dc2e0813b0405009e53c8a7114f6005453e83af060205cc26384cb00ca17dc25b845700e229d41da802714ea0afc1c185c5002e0fac200867101ca04e2013ca75030e253c5218a770dc229cc3ba846d13b61dbc4f680a70bb203f409081cd04ba1b042dc820302fe054c04282e8802b29f453b8a710022009c53c8a73002a29fc020ca7b015a1f8c01d401594e2004453c802714e6010416180ad1a4e0c040a18041058236e4608847919ce112c05b802700f61e3c21c8a71002229e453980530cf611444e58cad085601642818a7b057e374441e8691084e3ac42428e231dae0b0c0718e4d19f6030c0fa8575078a172c707845f02961a6400a40ad94f626d405640e38b9623ac357808f8d6208d2020c1471c9a004453c8a7b0226374476b8a710286009c53980530cf60ef452183011b72304423c8ce7089602dc03d878f0872172c49489b5090a3ac43538cad08560164281883d1c4601047118a790226009c0a180530d4e051c7268ed714e629ec3f187dd0f8e36e46e88ce700f6304423c80b70f1e19ec656842b00b220f422584390a06158c3b78a710b9619446138011090a3ac467d803b0186383c2098d270a8e1a4407784310ec6370c08a8251193238dc39a8154808326b4234808f1b72304423c8ce7089602dc013807b0f1e10e4538801114f2050c53980530cf629ec08986a7195a10ac02c85031ba220f40a3876f0b9601346938691084e370c020823f0c96232c15b80471c46) (ReplayFast.packedGroup 6 0x4424e8a7b014221c44b6824280a301440208e0e80a3011c01287d9059a009c24282b103f60a9c0fc84e51d9e0a947538e2300a101f653e80690e2e29d203dc51d0d5101a653c801100162a0424e806910f621f4116406984ae2a02005c069001629e454086d9011901de5408077150228e40598609045901de385894706ee08b2002ca730ede172c00284cd02fe0af415c40698022002c53c80690d622a0412b86af072101a60058a7900222a0453d86b10dd20e6c1c8882a80c32a0451c89a900c1018e3358a7a80c32a044b186af1009017615b870880b703cc10940518ade04d2025ca7710f6077c1c8403994f61e6c0f6854480532824403400b94fa29dc538800b14f212ac53d83250459002e00587730e2e29d2005c00b14f1004e3268e2b0fb20b3401d400b80161a9c53a400b94f6004c53f800b009629cc0248a7700721ac43578051147212c434f86ad0d621abc1c886a700261b645388a7b0eba02f405f80c102fa0ddc098875712b617a441d82410002239428e89ff0292053c44b815d04620c143dc86bb0c2e107414e847f12e218e44c883d9085211a44ce81790906085c10f802880a30034027ca73009229c41c18a7707221b641bb839902621d5c4ad883b048208dc47289ff0d76185c31c8070809729dc0838a7080731ac435786d91412012a017c9c712da15141fd87310e561b2c127400b8016232453a402b9b723044538804f1c2e140403187188017004c53b8a7114f629fc0348a7300920e0c180800b1c9a04dc47587df0bae161406986b1046e08b43d08001088e1aec038835d0071002e6e8867b00a2004c53b8c1108f233ec53f84b714e20c041c180491a4e1dcc65683e7098a17c447f805b017a175c1b2805d1c1e004c2868c1108f2002c6dc8d27074e140c2098a71031630a43b98049070619ec53f84b7060217dc1da8465073e13cc711849b09521ab4030868b005e141c01588091286198202ece23017a012453b86cd07060414707850d182211e467d800b1b72349c1d38773195a0f9c26285f111fe140c209867b14ee290469386cd1dae1a7c3a88c990c5e04f430788f10ca6017202dce0f002629dc2868c1108f233ec0058db91a4e0e9c26285f111fe140c2098a710ee632b40c58c291ba23a7476b8a7b07421a7c11b8c990d5a04f447886531b860ff46ec802501ea0b2470b80470fb201dc752802700f6092c02d407b9d62213c2df81fb051207e42728ecf1d8a3b1c4c88097026501c65398a770d9a045c08283db063e085a034c10714ed01861d88cad1d3a3b5c7078a7f1b721ab434f868b19321dfc21983d480b70e7c24d405194e2004c53d8a77119229d40288e4d0b0a034c35887f480a3349c7118a71002629ec33d8c1108f229dc53f89b500a229cc3b98cad07ce012434f8c99027a23c41c18c291ba21b3425b8e0f1b72194c6e18dd901ea385c0298eb10bee0ed423280170d5e147402d81050ba21c3441d87950a8a1ab40f183f90a0e126a02dc46509de13cc3b98a7300920e0c53f8301074208dc35684fd018a10b2029ce2b1c1e29dc2868c1108f233ec0058db9074e13142f888ff0a06104c5388773195a3b5c53d813d11e2194c1fe8251008e1f64166803b1c6e38e409683dd119e138c38c847b0f2616ec01381a480a3041c538403b8f9624342df81fb051207e427284851d9d004e53c801314fe29ec1928a7114ee12ac116401394fa00444948012804f15c44eb40139b72004400984f714f229ec0138dd11a4e304423c8ce7016e1a9c53a8cad07ce265447f883d08960e9c2818cef0cf63ac476b8a7114ee33ec682803b0dc2165c00682851932197c70784f9028a104c21885911c9a00940288a7714f21b840068a7b0b5e176411986b1072220ac11681f70cd901465398e2301d500ee673801314f613dc53c80270d4e29d46088479195a0f9c6778cfb1a0a36e46e88d27016e265447f883d08960e9c281867b1d623b5c02d8ce7002629ec00884f714f2009c3538a75182211e465683e719de33ec6828a771b72374469380b7132a23fc41e844b074e140c33d84851d623b5c53888df00821a7c7268e0f1932104c21884f9004a164447380ef1c2e011c3ec82cd0b7607ec14481f909ca3b3c486803b14e229dc53c85cb0b5e1dbc52087dd0fc61f1c4f686130c02205413089d90f96388c715403b80d2009c7588a71002229ec0098a7909ee237c7268db91ba2349c608847919ce02dc4da86a714ea32b41f3899511fe20f46778cfb1a0a010470784310cf629dc34f8c9909f2239c0778e17008e1f642428ed708960e9c2818413004a0b342dd81fb051207e42728ecf121a002452084b7135a11a435686b100c2261401d83ad02a2126c118815d13b61f444b986dd13b21d2c4a989550f96173c2a280530ae100ee53a8049070629dc2d7801314f21dbc53885cb148212dc01d892500e229d4024838305ce29dc3b78a710b96004453d80010f2a01442a2807b0eb21d943a5810280f729c449282e710aa1244266821f0376266c31e40718f8e22b4309860104622054090885a80d3388c0ad405b80b6109c03487df0fc6393453b8dd114f63044538869f0d5e326430581291c1e009402c4069982211e4673844b1b720e9c05b8a7b002226d43538a75195a0f9c4ca88ff0a06374441e8cef19f6)))) (q (q (ReplayFast.packedGroup 6 0xe9c2f888ff0a06104c5388009000a29dc0c58a730706012403b848f1852004c7268cfb0eba3b5c24e823702fa05c450886e30d3e174464c800f1b860ff40128105148218bc71180271c46007453c800914f629c453a800500161ac43ae8a7700ee08dc50885d1088e05c437187dd0c2e062c539849d02fa0e0c02481051a4e304423c8cad07ce13142f888ff1b72383c34f800f07fa370c64c867b04160e9c2818413091e30a40098e4d19f63b5c09289d909ba193438c87d90ad2385c715801514f61f7453b89b509a21e5401740159d3a0ec400a40279d62009c74e8029859200aa013c00914f61f745388a79000a29d40058a77031629cc1c1804900ee26d4268879508d2151424881e703d21984173401d94f21a9c5388a7914fe00b4005801d05ba0b0415d88f6803b29e4016803700720024538800514ea0adc014801d00163a747588e0f182211e465683e7098a082c6dc8d27074e17c45058503082629dc0c58c2919f619ec0138e4d1dae279464c800f1b860ff401282c91c4600aa00ec00914e200143ae800b093a151c11b8a7f096229dc0c58a7b14ea0284357893b06ee0e44027821300021d1c14e801c805329e401c800914f63744005800514ea00b453b80291d6229c40c58c29006e349c33d80271c9a304423c8cad07ce383c6dc869f1932003c6e18dd901ea388c70b8052807300145388a77031629e401b8a7f005a009c0058039046e0e6416e82c1057623da01cca7508ca01241dc80730d7e115400b403794e20014539818b14ed00b6005849d00ba29e2013ca7914ee004e5388a7b0012001453a800b093a1ac40098a730706012406987a10bae1d742a3823700be1f7c4758a7f0b0a08b400084b1088e1d1c35d829d00e2007602b80c10a3a17a40378073021a23ba004ca7114f2002453f84f7129e007438b8a74803b29c40028a790eba002c24e85470eda29da009c0d30331002653c806114ed001e33d8560800b232453a8a7114f200142eb8a7b11d60044005849d136a1f7c00e800514f229ec3ef8a71002226d453a85d711d6002c0048adb03ce07a453e866108ca004c53980170706012447b851d127e1f6c492834f005a1aa44cb842507e609ac1f187bf04f60a740038af10682019a003c1e7002e147453e8465020207a43308adb000e0c0403a822b06e20214545832f063500764b0892903ce07a453b8013148229cc53e83830092198432d82e71172261400e85a70b820764421401d80ca29ea009c6af011d00263f68a76800b2324002400783ce07a453e866114f626d453f8a770092005c49f804d00f623da002c00b19f629dc608847919ce112c6dc8d27074e393453c80b7002212745388a75195a0f9c67789951a0a282c281807d1dae00147588dd1107a007453c8a7b14ee29c400384ab064a08b2003ca79002201f453d800514fa304423c8ce7089636e469383a714ea32b41f3800b00d202dc4ca8a0b0a06374441e8a71093a29dc003869f001e109c6e18cfb19de341433d8c9909f2239c07785c3004a123c52084851d623b5c7268e0f1c2e016402385cb0ede01e44fa800913da1f643b282cd0b7607ec14481f909ca3b3c4868027002637940818de680271e4c42585b713b2388c009401d94fe38342858041007e104c2188c990b4a19ec00e83791c2e15c42ad87d9059a1b5401d4007801601a40f38a7914fa07a4330800708aa00045388a77006e383c255822c806f29c4005801114f201a453b8a7500fa00140f381e914f629f4330800705ba115418083830c8200dc608847919ce112c6dc8d27074e32b41f380b7132a282c2818dd1107a1a7c00784271b8633ec6778d05193213e433d88e701de170c012836106e21ff40248a411d623b5c726805908a6043c0c48231038a0ee40e881cf08ce07547118012806f29ec4da86b1000229f402483831482028443886af08d208b402d839111720b9c2d6898500722182003ca79002200147588a7114e601047078050800b29d4005806914ee07a40f38a79002229ec5388a7d0cc2001453f88f5000e005c47b893f008610940314007800a29fc538801114f2010453940059b7229d46088479195a0f9c005806919ce02dc4ca8a0b1ba220f453e846503ce07a4330807d1dae112c69383a70a0633ec6778d0514ee2b6c7268a79002229c41808007091e13cc27780051012005c1c180490542388c47b851d0d860d3c34c84a7106a109c34f8c990cf624fc27c88e7024a00dc02180ef0c760854212808500c6383c009886d0e5a0c9c0ce819b114500160058069000e12242408a7514fa11940f381e90cc229dc53c849d14e229cc2e5876f0b5e27d43568a410c0227440f08121000a216c0c087e50235018e25586af00c5004e1fe80251c2e004a028cdb914ea304423c8cad07ce339c05b89951416374441e8cfb19de341469380c309aa370c07785c314ee01f453c869f193219ec22583a70a06109c0128e4d1dae388c0ad4007801601a40f381e914fa198453a8007002e1152003ca79001601a40f381e914fa198453882dd1b7229d46088479195a0f9c67380b7132a282c6e8883d00fa3b5c2258d27074e140c67d8cef1a0a29dc7268011093a29cc613865113ea030c3b184d501de32646e184270b8619ec0038e1900a2002c0348a7714e629e43b78a7d00fa) (q (ReplayFast.packedGroup 6 0x79c05c407380d2071c53c407194f201a40e3406f83ce0b7a034c30f0449019e6568a750006339c139406394722a02013c00b004d00de00580368097012c540406193aa2a0202cc6eb150101063538040801b08dc3b78a73070602d402489488017018402c8005009a29f40058a790d4e29d432285e9001a09b453b86e11472019c3b78243014e16bc0c482310d62012c38788a10cc2084416f829700c60a0a033ca7b14f21a9c53a800d00b212cc0028a770dc229f45398383016a012403482370c6a045c03381b5008a05a40528a7e80d329cc02c8005009a29f453d8a790d4e29d432285e903121abc358806900ce079c022857b14fe08c418a837c80d3002c53c86a714ea29dc370818914fa29cc0248005016a0e0c0308059009a19142f4826d1472045c08c834506921c3c2aa866104220b7c2ee829700c5019e02c8005009a29f40058a790d4e29d432285e90966198410882df0bba0a5c422848f01a1018e24787fe80c329e43538a75001a00141368a7714fa018453980b5024625640c4879680c3001437781890f2d016653c80030d4e29d2014ce230a1622fa00dc0b10319002e53c802914ee0014136806103ce12540058a7f010e12cc1b9805900b623dc0588063003629f2031c2d7006203da014c029000a002c3438a7e80b329fc0028823053203fa019c033034d003e02683b50421002e53d8a79000a1a7c353826d14ea002c3568796801700a453c869f02b2001402686a714ea2194006889f071a1f7c136806714e602d4259800b092612542478a7700b2003c23b8673034e225406d803111ee02ac1b580e701aa028c2fc8118801f00a40f3849314ea29cc0318005016a24ec4d686ad14fa11a412286450cc200f447b82e3124a02a410a889d07c1002e014815900c600140268a7512761f7c13684b30cda20543d68487001e26b43568a7d08d209144cd8913015e0f8407080cb0015003e02684b308ee069c01885e9123619cc007877880cf29e42cc8a7a80c329dc3708a3910ee0182031ca7d0e2e018a02dc05b0639019600180cf009a099a031c06314f1018653985e100c1018e3538a74805300a4002406194ee29cc4f681d680bf12cc3598a7680b3281c51c805880bb198414b405b81ae03fa02cc6e10d6900e625989230072082202ac96912da26b2029ca7714820c4c4564051874a0afc311402b8fbe14c2011ca811472258a00dc01b0d4e29d200dca390056000c00d8005010e13040118469127601444b18881110608b2028c93b000a000c136809b014226b44008477031212ea011c6a7000a021c13681530046014c0e58a7303121cb2011c003012a13040ff40038006001200dc00500a629cc0438055096e1174011801f003609b40a9818703fe01444cd405580a629cc02a845d00921b84011801f130e1bcc02c876d0c290166267809280ab00ac43b8a390dc200ac2f185e5048214a2015c0050dc2014c5398055070600ac05e82bf082a13dc4e7887f09a5015626080050622021c0298a730dc2008c00f801b14720154498881313760b0c2208a7b0afa09b402f405580a60014188808706e600ac05e8a73070601243708a3902ae29ec02c89bb0c6e110c49d869f04da026c04e81ff1206025412f84db0bd61a9c02e86610d7e01541408119024e016c1df86ad1361016e00f801b01120f7c085811e80b321fc18081c6805701640298a7b00b60144002826d05860014188808714e6008c00f801b02ae130401581ff012a0174330821b045a06244a387c51335017e23481530d5a266c0ff405d800a0c440ab809b00560244396898108d20e4a02dc00506e6014c53980b5070626ec1b1887f038d01660298a7300921b84011801f08ba0afc00289bb06060bfc0c889870c2a1bcc3b6809280a700143708a390ede014c370800d01f5014e029880d0006021c49d897d013a14f4053405384e2151a015c09900a5009648685bf004a00ac144405794fe0a642c14053813e07fa028c6a714f1013e260839c809b12cc2d140418d5a1e5c53a4003800629e200ac8d91b72005200ec6e5003900a653c80030d4e29d2013c81d0ab60b243ec85bb109e009c01481f9051100ae0fe8029008200aa023c50b0ab50106020867680871f1c07c82128083121474e403f9a4e153c26a40378fb20b34017c02f006d00ee3248760806f3a7401b4039878e0f4c24c403785960bac013828903f200a401583b11d6219da017c90d0b7e009c14481f9090a00a2016c47907ce0d9a015ced104e900a67678274804f3b5c0fd40259dae081200ec4370b3900560a084348027050470c401186ea06fa007c18f0021002e1178a7c8013118c0804005800a29f2003ca75195a001a002ca7114f600140048a79011629dc357860a801300243538a78801329d40c48a750cf6383c6088479195a0f9c262820b1b7200740058a791a4e0e9c2f888ff0a06104c5388009000a29dc03b848f031630a453980131c9a33ec76b8015004e3ac4711802514ea001400e800b14f229c40048a77031629cc53d8077091e30a40098e4d1a4e304423c8cad07ce383c6dc869f1932003c6e88dc31bb2014c07a8e16804b3a7434f8c99001e370c1fe80250051009e539838314ea01244f583ff0d7e206a00aca750cf6383c6088479195a0f9c262820b1b7200740058a791a4e) (ReplayFast.packedGroup 5 0x7e00f8e0d07fa00c425584ec8063393410d800d14ea006c002803b008e29f42ee83b51d6200c2015c0050006171c2f6885b005e031c0ff402780820012010c5990035007e002895f14f9006625584ec802f19fc46a86ed004d00363538a7880170014259839f14fa002c0008a748013002400284b3073e29f40008a790d4e29d2005c6a714f1002634f8a788003019453c80090006013423283b5001619143308af114ee003c00082a304fe0a5c1e883cf00661ac400b87c714e6003410a816105e214f400c400b8016006a006c00302b209b400f807f03fe0994006400b800629dc00489b914f601341da826d0c8a198400782df04fe002c02f83d1034e00d4015802080170014005803880430ed42ee828314e60e342d7806b08a500663b785af00e50026001804f096629e4002826d02b2002400c801f004201fc3d681ff093a216c0064009809600140018a7b064a013c53b83b5073e12cc53c826d02b2015c02c800905861f8c53e8645001e0b7c00b829714e61dbc2d7823300a6180416a880b008207dc32c400980ca000c53b8059148201c41cf84b3000a09b40ac8055014a01043ba8867095616b40448a73050e155c004875103ee03c40ff400d94ee29f4322800d001e180400b863e80b31b7c052404f809629ec53c804f00b20292027c04b0faa134a025c003000a09b40ac8a7f0036021c34384c100ca012c02781ff093a29dc03680630de208943524057800a11dc3398033095d012e0d98004806300a401b402f8d5a1a7c0d840238006191447b8686803729dc0118a7f060200141b9802f14e6232453a8003008a0134043826d00b6015c10880310036189c03a402f94f2012c0118a7f09620c040028003009a1a1c043826d00b6056402b893f093a1bc40ff88f700da00c407685ed005e105c0d5404b8d4e29d2011ca770fa601ec03b800514fe021c03086f104da05642608a75000607fc0368a790046160c14d8a7b08ee1ac4025800506e6110c05a8a1b00f1012e539876f009501ee3538a7880f326b43568469133501de53a8a7f00c200142c1829b010e1bc413681590982000c0ff806d0bda29e434f86ad035d018653c822514fe001403084d280eb06144f3405b94fe021c25b830106e6016a028c4f700a1019600284f700c901ce521855480831a7c020400f8006003a021c789008500be06c8a78804b0094005802e80e307bc002406980d20c2c038406980e60c0403481c714f101ce0398069038e29e2039ca7b00d2001405a8a7314fe29e405c8073017a01d4358821d14f2000c192837d0f8e27d413885af03ee1d5203ac6a714e901ce039830b000a))) (q (ReplayFast.packedGroup 4 0xb1412982cd05660092000c22d003629dc28f800d14ea000c259812b0f8e086c002869f04da056400585a90ede010430080011c1a0c040438373008a07fc42d829b01060c8c46180dd10ce290453e866105e50006002800d14ea000c136801b14ee147c25981590b521dbc30085c70bb6349c0338ce7047a265447f8db919f6393410d8a7d0c8a17a40008a750006339c11e86331932349c00d84d5000e12ac609400187fa388c285838b1ba2193400084e30cfe1f6475888d5059a00a4012400b845a006c53b851f1a4e00340338a750006339c34f823d132a23fc6dc8cfb0c6619ec64c8cad14e630a42cd803f003e29f400d8a770a3e08b434f800d14ea19ec0018ce719f608f43198c99195a30a42cd803f14e6349c033899511fe00146dc815904da3934259821b0c8a01241c185e9007a002c15d86610046003c47b86051c1a3ac40ae83fd0c1a374433f88d5008e00dc2b380190f25002e0068a750006086c00d8a770a3e001413686450d5a01044538a730706012457884f319f619ec6738c99195a30a42cd823d0c6600fc6dc8d2700ce0d444ca88ff0a06393406689bb1c1a002c6e88eb10022059c28580170bd20a5c492821111ee020c1e8814c802f3a7400b40118d5a0014001826d008205642f6802f035e037c22684b90021) (q (ReplayFast.packedGroup 3 0x13542758dd100390006116801b14ee147c0068a75000612cc09587c70436001400080b5017a02ec034892d14e609b42f487490b5218040ac804114fa00ac43381f70cda06d402e88f6800308b400d8a7702561f1c09f80010086008453e800d14ea000c00285e304da009c5398159003604ac09f874f071a29dc28f84b30092002401e84e28013006c53b851f04361a7c002800d14ea19142f480031b72349c0338ce7047a265447f867b19f618cc64c8cad1852166c01f84eb14e61ae42f1826d00123ac443784b31c46142c2d684ab1ba207dc60984ed0cfe19b40da80150f2601bc47b86610c9a004c14b8e2b0c4a) (ReplayFast.packedGroup 2 0xa7714f2000c00080fa80070d34000ca790006000453d4003800629e43538a748007014453e400180360c941168a77000233ec0068d27003612ac609806714ea000c6738cad005a265447f863306a2006c2858e230d3e32646dc80070a06))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000804000000008000000000000000020084010000460200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000804000000008000000000000000020084010000460200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000804000000008000000000000000020084010000460200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 54, 58, 76, 86, 91, 101, 171, 206, 215, 231, 235, 250] 0x400088000804000000008000000000000000020084010000460200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)

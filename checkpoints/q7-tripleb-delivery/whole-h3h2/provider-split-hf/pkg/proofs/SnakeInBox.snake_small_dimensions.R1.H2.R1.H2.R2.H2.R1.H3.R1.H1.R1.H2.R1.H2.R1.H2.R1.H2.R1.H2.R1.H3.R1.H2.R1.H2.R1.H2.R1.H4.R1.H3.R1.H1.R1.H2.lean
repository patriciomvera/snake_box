import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3544a855)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2b45288d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e27c4b817) (leaf 0x142854))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xdc5b1360)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca38c62865)) (.fork (leaf 0x19226444809) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbf57723a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x11620c05803)) (.fork (leaf 0x1c22844f89d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x12d82a)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1c23646a8c9)) (.fork (leaf 0xee1cc33837) (leaf 0x11762744c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1a233c668cb)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x10ea1b)) (.fork (leaf 0x13a2544681d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe75c738c)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1e23bc678af)) (.fork (leaf 0x16224446889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xce595242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2bc53827) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x1025fd3f8)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ae34c4b857)) (.fork (leaf 0xfa1d439855) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622bc5382f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762744d893) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe25bd24e)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc6d8623e)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c62ac51883) (leaf 0x14c868))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xfcdf23e2)) (leaf 0x1a23346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1021f43a83d) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xb6565234)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x87)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xee5d53a8)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f63dc79873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd5da4246)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xde1ac2784b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x132834)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722844c889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdf5b736c)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13a2444688b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xc357f23c)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1c22844e891) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x12e8ac)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021e43b869) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb255d2b8)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xeadce252)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1a625c49883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xd1d9c336)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722a453889) (leaf 0x150870))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1318b2)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21dc39857) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x17a2ec5a8b3)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ba2744d895) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe45c1380)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1422741081d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xffdf825e)) (leaf 0x1de344678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e6394718c3)) (.fork (leaf 0x18622c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xba56d236)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7506a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xf25dd256)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ae2644b893) (leaf 0x141852))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd95ab248)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x20238440861)) (.fork (leaf 0x1762bc5588b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x10a60d418)) (leaf 0x3a43c86d0d61a630849052))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 18 7 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 11 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 25 6 (by decide))⟩,(low h 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61dc39833) (leaf 0x10e615266))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da3345688d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1b22644b889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdd5b3364)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d2394628a5)) (.fork (leaf 0x15623445883) (leaf 0x13b846))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xc157b2f4)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x12222408809)) (.fork (leaf 0x1822844f891) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xf85e925a)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1dc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc728e3)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ba2744681d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1298a2)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x10d1ef)) (.fork (leaf 0x1a22c448889) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x122894)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1622b41882d)) (.fork (leaf 0x1111a7) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1d432855) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1622bc568ab)) (.fork (leaf 0x15e2ac5388f) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe35bf37c)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f23a472869)) (.fork (leaf 0x15e27c4888f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc8589310)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xfedf625e)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be33c4f85f)) (.fork (leaf 0x2022043f841) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb8569236)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x5b036)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xf05d9256)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x124898)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762b4558a3) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x10960b414)) (leaf 0x1e635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be35c69897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1622bc5582f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e2744d893) (leaf 0x144681286))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xe05b9370)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19a2b44688b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xc4d82302)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xba1540e815)) (.fork (leaf 0x15629451883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfbdf025c)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3546685d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb4561234)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2023f460881)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xecdd2254)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f63d479873)) (.fork (leaf 0x16a2644a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x123896)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22a452889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x106605262)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1c23646b899)) (.fork (leaf 0xfe1dc39867) (leaf 0x13683c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63cc5d8b3)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1422744a81d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe65c5250)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da3946686d)) (.fork (leaf 0x12223c46889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x121812)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x130830)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da394718a5)) (.fork (leaf 0x13224444809) (leaf 0x125643274))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbd5732e4)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2402803004003004)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xf45e1258)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16e27c4b893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0xde1ac33863)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x1338b6)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61d439833) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1da2f45682d) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422644b889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xdcdb2362)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11e23445883) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe615429813) (leaf 0xc05792f0)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x14620c11803)) (.fork (leaf 0x1822844f899) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf75e725a)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c23646a859)) (.fork (leaf 0xee1cc2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x110a1f)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe7dc838e)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1de33c5786f)) (.fork (leaf 0x16228448889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xcf597242)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7e0ec1782b)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x102dfe3fa)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1be35c4b857)) (.fork (leaf 0x1ea1d439855) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1de2c45788f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762744d81b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe2dbe37a)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19a2b44680d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc758730c)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12f8ae)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1be35c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x139842))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11b806)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x5702e)) (.fork (leaf 0x1be2844f81f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12b826)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2744c895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xd65a5348)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb215c2a853)) (.fork (leaf 0x15e2b45588b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x10216d) (leaf 0x108e0a264)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3646b857)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x110619430))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1622bc5588f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdfdb836e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x15a2744688b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1c22844e821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfb5ef25c)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e434859) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb355f2bc)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12a824)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023c4748d1)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xd2d9e33a)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xea1942a845)) (.fork (leaf 0x1622a452889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x105e04262)) (leaf 0x1c234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21dc33857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x103145) (leaf 0x17e2ec5b8b3)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023e4748b9)) (.fork (leaf 0x1422744a88d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1288a0)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xda19416825)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1005f925e)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d2394718c5)) (.fork (leaf 0x18624c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xae15429843) (leaf 0xbc5712e0)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2102202402803004)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x12c8a8)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12581a)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xda1ac32863)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x10ae0e41a)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 22 7 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61cc29833) (leaf 0x134838))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722644a889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdedb624c)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da39452865)) (.fork (leaf 0x1962ac45883) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11e88c)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x15222414809)) (.fork (leaf 0x1822844e899) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf95eb25a)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1f23646a859)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb155b2b4)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe9dcc252)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x114a27)) (.fork (leaf 0x12e25449883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xd159b244)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15229c52889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x103e003fe)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x102175) (leaf 0x11462126a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x17e2ec578ab)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x112a23)) (.fork (leaf 0x1422744d895) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe3dc037e)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1d239454869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x120890)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xff5f725e)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023846f8d1)) (.fork (leaf 0x12622c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xb956b236)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x6a054)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xf15db256)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63cc71873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd85a9248)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762b45582b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x109e0c416)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21d439855) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622bc5388f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ea3945a875)) (.fork (leaf 0x17627c4e89b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe0dba372)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2744888d) (leaf 0x12c651278))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11f88e)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15629c51883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfc5f13e0)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746689d)) (.fork (leaf 0x104a07) (leaf 0x11e635270))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb5563234)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x85)) (.fork (leaf 0x17e2844f897) (leaf 0x1478de))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xeddd4254)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16a2744a893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd4da2246)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xda1ac2684b)) (.fork (leaf 0x1d22c454889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x107607262)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1dc39837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da394668c5)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17a2844e81d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe6dc6250)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16224447889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xcd593242)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14e86c))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x101dfc260)) (leaf 0x1de37c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea394718c5)) (.fork (leaf 0x19224444809) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x11d80a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14227c4e891) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xf55e3258)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x2023c440871)) (.fork (leaf 0x1da2b45582d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x10ce12266)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021c436831) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1da2b45282d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13225c4a889) (leaf 0x1428d4))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xdcdb224a)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca38c52865)) (.fork (leaf 0x1922a444809) (leaf 0x126645488))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbfd782ee)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x12620c09803)) (.fork (leaf 0x14227c4e821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x12d8aa)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1c23646a899)) (.fork (leaf 0x1ee1dc39867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1b235c6a8d3)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x10f1fb)) (.fork (leaf 0x17a2744a81d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe7dc8250)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1a224446889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xced96242)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xda1ac1682b)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ee37c6b857)) (.fork (leaf 0xea1cc32855) (leaf 0x13583a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da394568a5)) (.fork (leaf 0x1de2fc588af) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762744d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe2dbe24e)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2744680d) (leaf 0x12de54278))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc758723e)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xee15c1b817)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12f82e)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021f43683d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb6d66234)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x5602c)) (.fork (leaf 0x17e2844f81f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xeedd63aa)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x16a2744c895) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd5da4346)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762bc568ab) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x1328b4)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 1 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b235c63857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b22844c889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdfdb824c)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19a2444688b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xc357f2fc)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844e821) (leaf 0x160eba296))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xfadee25c)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1c23746689d)) (.fork (leaf 0x1021e43a869) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb2d5e2ba)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2023fc7b8df)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xeb5cf252)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023c4768e9)) (.fork (leaf 0x1a626c49883) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xd259d338)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x20230440841)) (.fork (leaf 0x1d22a453889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x105603262)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21dc39837) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ea3cc5a8b3)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023e47b8b9)) (.fork (leaf 0x17a2744d88d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x128820)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcad8e240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xffdf83ee)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e6394718a3)) (.fork (leaf 0x14624c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xbbd702de)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x79072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x149862))) (.fork (.fork (leaf 0xd219422825) (leaf 0x12c828)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e638c69873)) (.fork (leaf 0x16e27c4c897) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd9dac248)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xd219c32863)) (.fork (leaf 0x1762bc5582b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x10ae0e264)) (leaf 0x10f1d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(pinD h 19 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 7 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61cc31833) (leaf 0x10e615428))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12681c)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d239452865)) (.fork (leaf 0x15623c45883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11e80c)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1322240c809)) (.fork (leaf 0x1c22844f891) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xf8dea25a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23646a899)) (.fork (leaf 0xee19c2b837) (leaf 0x1378be))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb0d5a2b2)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe95cb252)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1121ef)) (.fork (leaf 0x340580a012223846010) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xd0d9a244)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1622bc1882f)) (.fork (leaf 0x1161a7) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x103e00260)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 20 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x17a2ec568ab)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x17627c4d81b) (leaf 0x144858))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe3dc024e)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1d239464869)) (.fork (leaf 0x19e27c4888f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x120810)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xfedf63ea)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x116a2b)) (.fork (leaf 0x2022043e841) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb8d6a236)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x5d03a)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xf0dda256)) (leaf 0x19e32463847)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63cc718d3)) (.fork (leaf 0x16a2744a815) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd7da8248)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbe16c2b853)) (.fork (leaf 0x1762b45588b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x109e0c264)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1be35c69857)) (.fork (leaf 0xf21d439865) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2c4578a7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13e2744d88b) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xe0dba24c)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15a2744888d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x13a2540e815)) (.fork (leaf 0x1c629451883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xfbdf03de)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746a89d)) (.fork (leaf 0x102a03) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb4d62234)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x5)) (.fork (leaf 0x14227c4d897) (leaf 0x14785e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xed5d3254)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2644a893) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd45a1246)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xba16c2684b)) (.fork (leaf 0x1722c454889) (leaf 0x151872))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x106e06262)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc39857) (leaf 0x1368bc))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ba354668c5)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1422744681d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe65c5388)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1da3945686d)) (.fork (leaf 0x14224447889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x121892)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde19c17827)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x104169) (leaf 0x1308b0)) (leaf 0x19e32c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1da39471865)) (.fork (leaf 0x15224444809) (leaf 0x125643484))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbdd742e6)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4e899) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf4de2258)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xdbdb024a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2b45588d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x10c611266)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61dc39863) (leaf 0x10de14426))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722644b889) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3a472865)) (.fork (leaf 0x13623445883) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xc0d7a2f2)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x18620c21803)) (.fork (leaf 0x1c22844f899) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xf7de825a)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfe1dc33857) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17a2744681d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xce19431843) (leaf 0x129822)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1a228448889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x122814)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xde1ac1782b)) (.fork (leaf 0x1101a7) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1035ff260)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ee35c63897)) (.fork (leaf 0xf21d432855) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1de2c45782f) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17627c4d893) (leaf 0x146685286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe35bf24e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19e2444788b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xc7d8830e)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0d019812) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xfe5f525e)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xb7d68236)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5a034)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148860))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12b8a6)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x124818)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xba16c2a853)) (.fork (leaf 0x15e2b45582b) (leaf 0x152874))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x10960b264)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 9, 57, 89] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c4b857)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1de2c4578ab) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xe05b924c)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2744688b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xde13c1780f)) (.fork (leaf 0x14e29451883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfb5ef3dc)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e42c839) (leaf 0x138840))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11a804)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023f478881)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12a8a4)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee3d479873)) (.fork (leaf 0x13a2644a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x123816)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xbe15c27847)) (.fork (leaf 0x1722a452889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x105e04406)) (leaf 0x1e234467891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc33837) (leaf 0x115623444))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ba2844e895) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da394668ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2d452825) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1005f93f0)) (leaf 0x1de37c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d2394718a5)) (.fork (leaf 0x18628c41803) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xbcd722e2)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x610a212422843084)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xf3de0258)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e634c59873)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de74282))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12589a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xea1cc32863)) (.fork (leaf 0x1131ab) (leaf 0x154878))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x133836)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1348b8))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b22644a889) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdf5b724c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ca31452865)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x19222424809)) (.fork (leaf 0x1c22844e899) (leaf 0x14b866))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x12e82c)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b23544c859)) (.fork (leaf 0x106a0b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb1d5c2b6)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14685c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xea5cd252)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x2023c4778e9)) (.fork (leaf 0x13625449883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xd1d9c244)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622a453889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x131832)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf21dc39867) (leaf 0x114621440))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1722dc5a8b3)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1141f7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x148689288))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe45c124e)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc9d8c240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xff5f73ec)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x202384688a1)) (.fork (leaf 0x14622c41803) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb9d6c236)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x73066)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf1ddc256)) (leaf 0x1ae33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e2644b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd8daa248)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1b23542c855)) (.fork (leaf 0x1762bc558a3) (leaf 0x153876))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x10a60d264)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ae34c63857)) (.fork (leaf 0xfa1d439865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x13e2744d81b) (leaf 0x145683286))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12781e)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xc658523e)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c629c51883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfcdf225c)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1021f43a86d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb5d64234)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x7)) (.fork (leaf 0x1be2844f897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee5d5254)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1aa2744a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd55a3246)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d22e454889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x10760740c)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c4c859)) (.fork (leaf 0xee1cc33857) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1be35c678c7)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1458da))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xe75c7250)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1da3345686d)) (.fork (leaf 0x14224446889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcdd94242)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x620bc1682b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x1025fd260)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x15226444809) (leaf 0x125e44486))) (.fork (.fork (leaf 0xb615429813) (leaf 0x11d88a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822844f89d) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xf5de4258)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdc5b124a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e440879)) (.fork (leaf 0x17a2c4568a5) (leaf 0x15587a))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x10ce12422)) (leaf 0x1aa34c4a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 15 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xad637c8a390dfd0ace2b68a1b0add0aae396851d0ad90a7e493897e85371a0c3408162853327ac18542958fd6058a147c9690d7228dc358428b81be04240b342858c7228a431d42838f9a1f3c4bf427f8a9e286c2a6427b92c618245148606838330340e08c0e84d31f0452087be84c71d844888892844b08944b64261873627641ce425f82ce09243b487c68443097c110425d87e60fd431c425592c6127c324861084a725a449486ae84a303d41ca424d849a1d0a127c2eb05ce0592126c6c904971b1c124c7d10f96059a123c49f0fa21eaa122c345083108f61a8823b8882103a111c831044508de18f830b04630a4c14a8160844b04cc4048223906a059a110c25902c1087e222840e843b1f743f0816284370a441478160826725b440281331011086613f827b02c1084e12d81d684230a141418160841f386471441cd839a31c2106c1cd18dd082e0e68c6c84130734635419983322dfa103c19916f908160cc8b7a840706645bc420183322dda0d1c1a316e107fe0d18b6e83fb068c5b641fb83462daa0fcc1a316d106ae0d58b5283ef06ac5a841f183562d3a0f7c1ab169907b60d58b4a83d7002c5a141e9837a2bc20f3c1bd15dd07960de8aec83c706f457541e1810e2b3a0d8c1b1157d077e0d88abc836b06d455841bf836a2aba0d0caa1037e068454941dd837e2a3a0edc9610ee107664b085c283af0c6418541d58c86283432041d3851605820e8c6450b5e183a0e7c5890b1625fa0e6cc650002319a0e5c05f00b106e65638ac9035b13ac4b340778a0201dc4b441ab968e05d45a441a396ca2d9c07cc5c112d203e44b7419b96aa26dc5ab419996e605ec5ba4195966a2ccc4d88b0a817302e458f400b80162cbc58f8197001606940de8b2f032a2b845788b03001606f40438b2f032a2cc458b8b1916162bfc57781cb15bd065e57a89af15ed065658f8ad713422b62005c1cd033206f457981a515ca06e456a81b1158a06b40cb819b034606ac0ca800b1c4e389452a400b8016298a0cac19514e106ae0d58a7a8347068c544419b83362a620cbc197155106b60d68ab6833306f40d28087036206d45838b0915ee2bc45708ae315b22b4455f8ab1039e06840cc8a9115262a34540808b14fd073e5508567153907360de81a5010e2c6c58e8b0b03922c0c5788ae303972b3c563899b159107265858af513522bda0dfc1bf14fa05a453f41bf83322a020decae702f22ba20d2c08703722b4a043c1bd037e06940d0819915462a9454e8a9115262a34540808714fd06fe0da8ab2837b06c456041b9837206d40d68ab4837306c456141b59556000c55641b1957205ac55d41ad832e069455341978336065c54b419b8346066c54341a38356068c53c41ab835606b47128e2314a506b60058a608357065453741a5832e068454a41978336065c542419b8346066c53b41a3834606947118e2114a106960058a5e8347065453641a1832e066454141978336065c53a419b833606847108e1f149d06860058a5c833706545354199832e29cc0cc819b1c3a386c525419b801629620ccc19514cd065e0cb81991c3e387452641998016296a0cbca69032b257c532400b92b6295a004c0091406002a0c1c0091402002a0c0c00913fe002a0bfc00913fa002a0bec00913e2002a003c00913a6002a002c005131e001a0bdc005131a001a0bcc0051316001a001c0051312001a000c001130e000a0bac001130a000a0b5c0011306000a0b4c0011302000a0b3c96112ba25ea0b2c95f12b625e20b1c95d12c225da0b0c95b12be25d20afc9530015057649b800a82b724d400541579262002a0a4c8d50015051e467800a828b21bc005413f90da002a09ec789000d04ee3c3800682731e1400341358f06001a099c781000d04c63bf800682571df400341298ef6001a093c779000d048e3bb8006823b1d2c001411b8e92000a08cc73f001504562ef8006821f1774003410d8bb6001a085c5d9000d04262eb8006820f175400341058ba6001a081c5d1000d04062e7800681ff173400340fd8b3e000a07dc599000503de2cb800281db145400340e98a26001a06fc511000d0366287800681af143400340d58a16001a069c509000d03462838006819f141400340cd8a06001a065c4d30005031e2688002818b133c00140c3899a000a059c4c9000d02a62638006814f131400340a58986001a051c4c1000d027e25f8006813712f400340998976001a04ac4b9000d024624680028117121c0014087890a000a042c00709060012041c00709020012040c00708fe001203fc00708fa001203ec00708f6001203dc00708f2001203cc00308ee0002037c00308ea0002034c00308e60002033c00308e20002032c00308de0002030c00308da000202ec00908d2002a02dc4610011015e22a800880ab0944002405384960012028c2490009013e1228004809b0884004404b843e0022024c1090009011e0828004808b0404002404381fe0012020c0d7000100fe06a80008073034c000402f81a20002014c07f0009009e02a8000804b011c0024023804e0002010c0230001007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x151e170899f05b5150e4b3869914261a5a15ac2b512d5105620a8972881f103c4b94417882e25ca1cac39512dd14f635b89688a6f1acc4b445358d2a259a299c69312cd14c634c89668a5b1ad44b44519800e1d0a28bc61112c50ade15b896c8a2b00043a64181830224e2232c0050f15060e0c184648a271bec4b545118dee25aa287c1790a2d1436403896c844f0004113450b901225b2265c003099514260ba80da85730ae44b642bf857e25b215ec2bd12d9141e0b58058805705a40154397872e25ba1cfc39f12dd0e761ce896e87370e6c4b7415582aa258a0a7c14f12c5052e0a5896282a305444b1415382a6258a1e5c3cb12e10f161e2897087930f244b843c7878e25c2282c1750b4506de0db8968837706ec4b44503879a25c2280c60f12c513c6304896289db060c4a544eb91fa25ca26dc90112e5135e37e896a89ab1a444b344c391fe25ca252c8fb12e51046208897288cf05ac26a428f8dfe25aa0f8c6f912d5079637a896a836b0024233419792d21afc1474035806a12944b1408f83e2023c59e8b330b062cd2047c4c303ca2c7c0cb81e5163e130c04781b516222be40f1845f0372077c0df847903ba2a2c4c98a8c832f2c2c58781970369023e57a808f15ed134e4b586f7145a1bea0a6c14d12c506964b7844b12de03d40d244d1814202740b044cf8e0e13a42a944cd977219345dd448f82d21e3c259848e8993210c425897e898f0f2c4b8447988f22a7a0f2c1e5164d11b62368dec898b11b46f544c383ca2ca20dcc1b91595117e22f8ada836725a403a8215036513064b6876110b2201225fc3d906860f1225ec96709ce12ee4b386c10d290c964b683250ec2203225ccc0d0d8a303a253c97107b20fd41a183ca893734ac41b8d2c892b128c3d64491896a230431c448d8e5a12a4321448b8cae06440b3800502c9122662581e11891121e60d8c1d181a303c60089d117f1121666d87d319b9120e03b807309031abc4b4447f8612269c188447d8e5a1bd21fac3f512dd11ee07a839c88af0fcc129441d8492115c0b343ff921e24244bf43c384e60c3a1ccc30f13b60c22129c3cb13ba0f0a11dc833105e25fa0f5c23b12e5079e4b484ff04a50786399896a839313fc2b641bd813e02a43d241ab873225ba0d2c3ff0839068e0b4848e8337259c34c8a250d2906664b38913017316b4348408785d20b944be400b833611ec0cc81a303622d8c0d581e703c2002c04381a5037a2d0c5998b4515ea072405c8af7166a14b456440b9959e2b8c05c8af7166a156c56c40b995e22b7c5778b05162e02e459541e183c22bfc0f581951625079e0f5819503ce2c5c596800b168911ee0908b8c83372e845cf847b171e066c5c8447b83622d7c0ff820703ef04845c541b183ee11ec0f28b2d0362079c58c447b968207945938b1f167e2cd44d98b3283cb06c458a8b13039206d60d08afa836306840f08b008343079423d847d036206d423c81a088fb06e4566447b88be2b7223cca9b096e2a7223bcc57000e316223acc97000a3262239cca50f22329a238cd5b10d23572237cdbf117236f2236cde9080a379a235ce090306382a0f4ce110012384a0f3c1e1160a07a422f81a515c107860f3846b03720782235c45f15bd04865c08121170225ac2f68b828243258c5c1812112e111a6645896f048632220d9c1b312d1118e4b3891308c316d4348445f95ae01dc56c445b8ebe203222cc12b0246224222bc75b0f5d115642a885112fd114e20288d7082d095e36086bf049108ae0008257045511462558166845708ac113444989c61a6a223c69712cd110e3ea8166826304ec0988894887b1d7c44d812b02761f0221dc5cb10d61dd221cc4030a32146c0b1443792ce245434943ad9b420eb46d144358252048c21a40b38c7a04040598166886b25b42168a45101510ce06980e90add10be21486c9050510b6401896c88571a3c4b341018c72040431e44298d9a1b4412444278e6a16fc31c41d3850e074a209c41312e51096396856c883b09041ca441b8c16258a206c5ed12d5102607f81070c75101648e8966880715c41f483fd8afa059a1fcc97107be045c1e243f781e606ca1d2c3a5074e05921f6c35f06ba05821f5c7d90fb6059a1f4c571019e15b21f2c80512d90f8e211834b08310f6e424884f02cd0f564b883cb13c20f120e3cc0d038e303a1e8c4df0a9d0e4e4b5870d07250ec612481670e9e1eb2138c3f104e10ebe4b587290cfe1bea1d5c70d0ded0e4e4b585e30a3a1cb415a4391977e2f52138c24104e10e2e27986b4870f282c2bb438392ce13a44b6438192d6178c37f437f92e20d441f88362868b20344b642fd868a0bf21bbc97106a20dae1f98362853f248c14f43698bd216ac2d1436592e20f0c4fa83c686c70f0c4b8417f9ba205fc6e9434f927a25521a6cd2b05da34b21a0c167067f1d6c406433b9246249c141433791fa28e4481432f861a279c184432d99fe344a0becd6702fa35a217fcdf305fd0c6e1448308862b0d44207430793d21052181c6b912d10b261648dfc85ff0b246fd42bb857625b217ec423082d0bbe43484b505650b8e28c84d485770aec4ea82bc85ab191c325897e85a736841d48da285a323141e142cd8f9228343e342cb8f4e29043d242c99bee06046fc42ab896a0aaa14ac7ed0529) (ReplayFast.packedGroup 6 0x14140b147378216111a399c40d12c51b0e361897e8e4b348c69b471f87e2140a01ec03d0c211c6612481670ed21f2238bc31d06151c4e3ae87aa8dff13c405185008dfb17246bd86f70df7361c37ccd991b511bde2e88469059212240fb82ff03d10e861d0897c8deb1b040b346f381f20e52376cbeb1801188631089708dd71ea451d87aa8dcf138423346e38d8214b2370c76902cd1b7636084f70a591b5643284ff096a15b2368c4dd08cd1b2e449810b11351b264b485bd0d7e14f2363c577142e15c21a0c761014b1e9c05287ae844b25b4112822309ce0d0235cc49d0afa15521eac97107b20f5235bc57b09ea15ca35ac96d0ec2246c1f246b190ae128435846b38afa0a2a358c4e90e2a153a357c4e10a651a9626a80d7088d1a8e2bd84e30aa51a864b6891b09811a7e38283808d3b103c22289688d33024c04b81608887110c36786d30d31110e36586d30daa1b3c221897e8d331f5c0b34697833e0674300469592d214f429685bd09e60922349c5b3115a2242347c24310520b5a0abc15712fd1a1e4b1814f136a05521b5c11306d519ee1fa83f10f7d19b648d89668cd713cc2bd85788ccb125c0d146638be217bc0b146618be60f1232fc11702c1197603b80750ad9196e3a987670a29195619a808d0625049e3df87c3024e02ca328c5eb0bd2058a326c499034510064b780f5089606943e387c3048610041ca464180da06da31fc0d101be15ca31bc89b11321d742d98166826b226409a88928c67095c12486318b6614ca313c7570a2918964b684e70a6a03b428546238226258c382840d051d18861e289c70a05186e03b84fb05b508a611482268c2300b404b81110055183e11f822685fb0bf44b94039807200bc207460d92e61114207860b833e06740b04609845a089a0b9c7210e06144a0b7c16f02e6093a1acc35b06b20582303c16f02e60592302c4230831180e293846686530ca442c896c8c0309ac13681608bfb21c443981628bf721c42fcc76d0a2917de69b8d39069a17d668f8d011a1517b64b585e30e0a135a2f3c96f089603cc1ca45e59b02364a104cd771aa608222efcd2f1a8117766838d208bb7341c68d45d999c233da2ebccb7199507ee65b8cd083bf077c0fd45d5982630a22e9cc13185d122e1088bfc88f32f9c5fe447797ce300a100c20117a904860908bae88eb2e545d7447382422ea2237cb95175111b62358479182911ae108847717fd0846108847517d10846100847317ad08060fc8201178107e609081f91755072e0b580130422072a090c1ed02422e5a22ec64f0312122a227c96b0be21cb429486f485c71fb426e816b0cf213ec171436982ea21cc3428368877725143b941a9889e06a20ffc45d077506860d081fe837f068459181bf08de2cea0f6c1a103da11ac592417f82fe11b2238c47108d9158e0bf85628ba311c42b145cf9b3e36ba2e6cd9d1b5d172e6cf8dac8b9336746d645c79afa36322e2cd7d1b15170e6a5820c8b8334a469e45bb9a4e34f22dbcd291a7516966938d3a8b4733fc68a45a199ae33b22cfccd919d9167666c8cee8b37081466141cd986a07322cccc370399165e6058c1e8b2b302460f4593981630822c5cbdd17e516265ef8bf48017002c5e6420780162f2a0ffcb2303d906860ff81a115f907fe57c8b1083d337fc0f441f79bfe3812047c08f176507760478bb08017023c0058bb6836307745cc408f8b1207dc10381ff011e06c45b0458983ba2e722b3c1dd173507a670181e8859337d4164446d9bca11b22b1cde308d913166f084c48913377c262417f9b7605fa238cdb902fd11a66db846888bf36d422f420d9ab20832105cd57041505f66aa817d08e235820bec17d1ad9081664282048407320410141fd98fa07f20fdcc7903f5073662381cc83df31140f741e39886078a0efcc3f03bd11e65fd847797ca11d65e98473977a08065d381f982422e4a0f6cb39037d04862378121040207e45ac8b3703d904860908b8488df2c84235caf9161906e654681b8841f2a2c0dc41e9841e07a42358e0e83d307a470b420f841e11bc2358e0c88df07a470a417f82fe373c2378dc482ff05fc6ec446988d237342378dc288d305fc6eb445f88be372c2378dc088bf05fc6ea420d841a11c46b2420d82fa35c2105c20b08e2358a105c17d1add082610484711abd08260be8d6a840b081410484691929082623a8ca2840b11cc6584203840608142348c92840b11d4650420388e632ba0fec1fd040611a4648420388ea327a0fec473195907ee0fd81fd08d2323a0fec475193907ee2398caa839b07340fd848918a907ee23b8c6283df08340f7848918a507be23b8c6083c7082c0f1848918a1078e23b8c5e83bf08240ef8489189d077e23b8c5c83bb0774102808f16ba07f20eec121171106fe0df820303f607bc5ad41bf82422e1a0dcc1e308be06e40ef81bf03ba11e22b0c5b712cd0d5e1ab896e8877371c1fa8dc8849b21cc2d686770a09076607c824303b210ec0ed4007800e1c0c1264325863a0c9222dc31d12da2444192434f92da210422d434990d20c3a06dc1750692038406d405982d601cc02c427982d6017c13c8058801300241a743d18a420f422aec8690635156e0b582e283a307444b1423d847a25ca2a5cb350b062cca129c25312e1152616e89d905bd))) (q (ReplayFast.packedGroup 6 0x5dc5d149359a6624ce43e8d4302f924c64518da28f0719243c1492f87e625ba41dc83b08d124b6169896e8bbf336c4f18cdc8413177c104441592e610444f68414925712d43e1491f92d6079450e84d68a6f14b45138536923b19a427e86d0885728bc215490f92d22fdc25c89099802305a41cc963094220e237dc96f07e60e6c4ec88fe838f11a443d86fa8383071c0e0897c80a30e54028839c890f30742438bf718010f8e13b844507c5183e1a9860e87670ecc4be43f792d2112c1fb418f981a1b3c607418b8316063c4be450780e2141a483cd371b52351c6cc820b120b21ec6c348d192c6045c46849038e1222d4276490192de0fcc1ca48ff92de0fcc1ce43b5876a25ba47ec3d912c523ee38284d491f3158444848f38486151a15fc2dd13ae0b6a071c0e101c6225215cc96d057e266415c43ab92d619441d548f180ea0b72471c70709d2153a468c96307be234246dc80d0006059246ac673122a2412469c00305ea0592468c0330299233e48a84d4919b142435248cb8d4a2032464c18b031e021a062c1630bfa0312463c8c712d50e161c28966918f1c9c2f648bf92ce038c48984d48e1715840a845098e0a1c2c0a743858ce6118a073c0e7022e1422072c0e5074e0e1245dc7af014a04e40b348b390ae217c4b68273062122c65dc8bbb031206440b24883867a15ee03a82d687fb15ec1fe4045829a01140a748818ae228542ba482181f206aa326c4b50ae108a613a823f0451015602a816484f301cc13c421984321c5a2f5c5290bd612c432645258a4a0a3a40ec5fd0c4d1bde3b2882f0a29083e1078d9b0b9e20ec37b47478a3a0a3a37ec20f103a20846758cfd19ca1bf22e1c20f0e8d159e10786f688e3083c238446d903a170a104c821103a082222fc20f08bd05f640e817c887710ec2b341df8746077a0fec3a303f906e621d81b908da30ba101c3a30405166e1d1859a83bb10ec0ee41b1887606c2090c1b908760482047c43b011d122e21d81b9091511ae21d81b908d511ce0dc843b08e521fe0dc843b08da30a2100c43b037208020fcc43b037207e20f6c43b037207b20cac43b03720652108c43b03720844601458b8016162a2c4c00b0b11174610785d082ff083c0bf4563841e158a234c20f08d1171e41085c68b8b20842e2420b903a082a106c81d1a9a083243ec8211af121ee4108d7a90eb1484291816290bb2174276486f81e61422436c16103a621ae11f82d6804b0534012815288fb11f44b541bb81ea06ea430c34312dd216e4b68163108a1d541f24853890e2f845f544a980fe12a420146cf8da61b3c0b3484d92ce199c425c6c10335090e121896e8a17143451d850a908b1f943f3816285ef258c28b8a2308350bc617882f712f90f0e18e83c2857725b418e82ba90872cd42c18b32907f2bd428f8af68eff25b4681834d0efd20f63968642907736ac6c88d9490731c5427848379b4220346d14833837210ec0fc8391099920c61e289f9078d20be3c6878f02c520b61db896e904f096c18f829985320c3240cc70512cd081e434832e801710ec10388271746208c40c800a904f0774005482382ee2e3a410c9711ae60d5c6ba443b96aa15845ab420f887625c20dcc1b90946083a40ecd5110be353a40cc1b1011d205e2668b90819725b4273884f0859031e06580c70ad920564b9843f05f9203645688ab02cd06fe4b389690d8220340df481192ce25a436084bb101b0334296480b8f8a0404124480980ee13fc16d480784720b9c2a34313863a0c4a402c5b3018b1d5c449408b818a022c0b146dd84820cc4170402d8dba25a2015c02d0055200e2b980990ad920060b386370eba04ec3d746b98afa127435c8a0f0aa11b8e4b484f30dc51ff62bf858112fd1fee2bd84f30aed1fe63ed8a0f0c611fd60b384ab08051fbe2bd84f30ae51fb64b3807d010216cc31b8115088d1fa61f983ce8fc71eb43d784a3117205322adc4f90ab518c64b386bf0c611f6e4b386bf0b66111a13dc963116e16d413d410989aa042429a47d989fe0aca3ebc1030c751f561d282608b0f161c2c2897e8fa70f641e247bf84ca1eee198847e8f6b00fc300471384921c4c0b347b18c8a16f40ea474184921d0237eccfb1a22348c37e478b8492059c3ae87ae8f1303e40ea473f8e7e1eba3c3c3f50f8516be220841883a3258c32285af03a2282428b478581a2037c2b743a192de112c1d047838c8a059a3a8c7510a290e8612183a081ab0354066856e8f03259c36084e7037d1dfe685838b9a3e34ca0dfc9670a66288429a41a192d2092412b838a832b06840ca81be829305244bf477d9976333a3bdcda1115a368a0bbcbb902ee2eea3bccd2b05f634b23b1cd831b290e861d081aa846725b43b1895b04651dde0fb81e88eeb2ee432b8bba8ee72f8c5f54197832e25a21edcd2b07b634b23b8c0ed01ae142a3b7c9690b7a0c0c086863a81b30d1406c83e4832f16f40cb476b8eaa14523a9c761117202923a6c7c3147e1f123a5c4ab0f851d265dc864f17751d1e4b78d9105a617246cc8da90ded0e8e639876518e90e861d183a08e8b1d8444e4743925213fc0f381030a591bf62e085f70b86351c2e2820b0df91b0e35e86c28e83059c20e875b0e7f28243d6473d90d212d43e1433f90920cfa39dc6450c8618ec20682d08e73) (q (ReplayFast.packedGroup 6 0x83e50b8205041e170c4c9483f940220fc49b41cd92f6285c0e64a53942e083a37ec97b142e1bf2419ca01107e20ca2b3ca170acd17664bd85d8837320fc50081b88b4725ec2d1432d92f60cb2090c83f0241122e41f8a01091511ae41f8a0108d511ce41f847290ff20fc500887e840320fc5008200832b20fc0ca439194020e42108ca01107e08422c5ca010b15002e500800b17ba2fd2164ca1705910bfe50b82fe94a325ec67d4a4f94022f6a526ca0117b1292e4bd8cfc948b125c24744a390ae128c2a74a3b90ae1ad251ac72907fa15ce1c38572946709243a6491d893a132a217c8751239092e217824b050528be4b98417139e1042516c54f0a560c22515c51d07fa15624d6c30b135a0c42514c13305151bd635f86f4944f147c2894a25866a0c6a1dac3b502f22032511c9df0bf528862258988943b16b431945d3896a0fa4093437d8ba6078a15bc37b06fa0ada2efc5df198d285e4b78def089a37c22c4ca0117b61622243cc07090d28564b387cb0fa20924509c4e3142328142abc553140e155a39bc1150e6d282603b806b0aed1b1636281c512d10a2e34584cf0a9e027c1454a0589aa0a2c29a4a0392da1d6c4f44a01979e257c5e8462192e20f7c310485392d22fe4602885293ff25cc211827d082127864b98289088a25cc4f0840e93bb215c4ee49fd920a366232fc11f0cbd27de2ea81de93eb176c10449a385be268c1704641888a19020e1cc0d0386303a4f9c1c517c2303c5f58908878f22e41e349f190be0c420fcc83f163e210c0fc41ed907e07b24f6cbed180226524afc95f12d527ae3fc8cd293d325b442b84e90859279e18e89e5811a0c3a4f1c16100e60b5a4f0c9f70825277e337867102c507b642181ec93bb125c3d6479587be0f1a3c9c7930f2a153a4edc125025a08c2186c3170619276608f81170461271e03589c6806700d401987ac8af7112c2bd48838482112c44149d785d601ac2a449d592d61c1c26949d384861f124e8c96b0ce6134a4e6c0751381272e0f18c171859271e17d8548938b09dc4dd49c185ae279416c49bf8efe24ca4ddc24f100e0b7403581649297360c2628d951b4a117a43dc4bb10f5171e4b684e9136507be176880e81b703cc06d41e38b8e078a0e6c5c70b26301c0e68c1b0b3630c42d081ef065a1fe42d28cd3011233a42e48cfd1296159a0efc5c703bd26e62e381ee8b33171c2cc49b78b8e07324dac241059926ce4b6891507c926c613982d705b60ccc04349af820a18ea4d5c44b00da0b6a3c3c3f10f0d26a616e82db10d2090c3e4494592ce13a44a244218842060a4d2c5bf049926864b08135022a059a1e4c97106860f641e4402985c200a416b499f92e624543ef84ea8e0314743838700933b34dc2fb899b8936345a3b9cc1b090e12e43b944c392e619fc49e892709850ed61da882d02c90d5e1ab8970933312bc4bb49978d9e259a080c4b50e5a04024cacc1917c211e24c9cd7f1b05262e4b885e31316198246dc82d11b51b5639a86d48a2f25c438f89c306fd140628b8a090a0107860f0856c931f259c270867909a9263625686490c7911661118167101a1d7c22c846491b70ed446d404380860e7a2f0c4fb0ad916ae03280690bc216ac2df897493170f7c4b1498992de03d448049878cee19e40b1498599b60fac66e498380ea0cd416b45918b2212742a645c798761c6c61c408f8b8e023c4c08bac811f023c5e3498197722eec4e58ba292f733cc1468cf092f3259c48984d492ef148c33249758bfa1ce238bc27d0e2d2596330896a900713fc40146758cce19cc33a896912e6110413e831484a325bc22082508e3f0d4438f4961912a28f444c495f8cea259a4aec5270a52058a233c4df08cd256e3c8830a86b3004c007896f06b2110407981aa928b259c48a87150cee25124a5cd0f1b52348c6cc8d371282241243ecb9108ea258c5e18bc502ee2e8c237487b8212059a430c7290a3a15ca3eccd331a6a126c68b85da8b2f21943ec45938b2e164c6068c0f180a2fe44e88bf68c67244c449415f92ce244c352415782be055a2e2cb1f107e0652236c63312cd0e8e23683a2841b08341d141fd841a17120f1c1e303f907760ee8bc68b8f023c5e443a390f6171a102c87b1b1105f60be8d2f1a89080e10183a3040a331240ec20319811fe61018cbe82fb05f443e420b9a92082a38dc71b12cd1fae037881c8c4b18944b3474790ae252a073c0dd01cd1d0e4b5872d0e8d12a603e84a88e7b25c446288610a051a7e3fc89668d3b1d0c4b4468f86621cf2301c44d0d1d0dae1b589708bf71a7c4b5447b8ce625cc33a86670d3905ce0b9896a879b1fac2fd43b38ce213843014347868e08fc304425987ea0f320e5c96f088211ea01dc00d039500ae01d802a845309641a98228875b36846d183ad0765142e285896c84570d1c143823f0455141633785a90bd214124acc67109de13643014957880a23642094475887611d24aac2730db9254e3ac880e92a30d4c1aa8160929f19cc252494d813e059a4a5c4e9128d252624e87ac844f0fb411349478ec2246c40749458b521352231c96709d21c54231494387ae0f124a0cd47041524fe25a863892731c9c09346438fbe25ca215c0a70132190a088c96708561352044c46d0b8900ae0448111005524de0fc82010722) (ReplayFast.packedGroup 6 0x236a2aac5bd081218ec087896085bf01dc16f41bd893a06f42aa48f1888a23c2077c969088a06740774ac789d21c1c0884ac588ee078a1acc19d10de0d6446d80e295871c6c55e4ac1833a08f255fc19f047907de33386f50d3507a60fb81e8957b25ac3338727051d295626f83e48b8b171452a4a17942e059a50cc30314321b2255dc10f112129162338875148a058a55cc90f0861238e42b849711c527ee4fd84108173259c337870701712ade3838742956b06542374ab399a62ac66748a4e863309f418c89ac955b0a245564231846207aa54acd851b2a36ac234817f03ee2a540f44aaf99762a266698ce90b4616945444aad887e103a555c4b50e6a165a544cccf149e29446918a8894ef259c5f084b914ed2a56262845f1b4a369c1698d7f0bc925d63318974950b349469b4995977206345dd41fb83f6121452845c597f225a454a85c51329119e290846694972a145dc45d58baa175a514cda111b6368a344cbb90c9e2eea332c331063516ae4b6868914510a6e03780610535146e3c7851b0cc9166603c86810b55080e2cc8202936f26dc101459b8b32166a164c9b70b3507de16481f68b47292c2d14a8194963442527ca4b1a1d07760ee8a4e811f023c52749b9986626e2526cbc5149926a6226896e85171a2414542bf857e26a220fc41f12d929ae540896a94b7296c4b641f183e225aa51dca6b12d917e63ee85f8944328844b746418c8225a24ccc5f113311c7e38f897094030f7c45c876105951bde03780790ded1fae03387ea90ff0d0c08983d90fd117ae500896a829313740a44589947625b2130c26112dd0d1e3c785ea81cf0d54073427584ea0d1a214c4290efd036e06d858910dd077e43f81de8d430c743504aa987d209224f3c27d13cd27b661184308ab70a244f241e38ab627b20ebc27d03ad06e60dc81e28df3172437c4aa784461d1a552c39108ed21fe5f0887e8c7312bc31c49919b4a1dde234845f0eed0e2e1c5820a82a7054c4c8815095471b240d0487d90fa2932546c6a113c911461d9895900ee09243e489a904860aa416b850b10d2212422887c2940314743948a808cef32ec549455b9536305a099c967026619dc084855a83b7090c0ed49b19362280452c432186420c642e34a7993de0b8454682da93e71a8418745478e6a0bba159c54705c2202443482b293df28ec4f787468b8b0e4400289f3116116262b08898883f139c427850a87c32e440d8808f0b12293c5f78593180a306c2cc859b011a1714611887d149a29e20c1c3e1083e0c8c0fa8182954313e41d94a9f922a25ca04cc0a7013218ea2c8c6f50b221b0a54ec7fd0aad2a6e25c8bf88d0f1a1c0aa894b8ac2224a17fc93312960bfa221cc0d0886303a54ccb0b1722258c58f8843107d2a5e19a88f0952b2fe460b8995152a063a4f2c33513c929ce1028d988bab077c5398a7b0ba92a563ba839089fb13f42a7494d8a9e25342a94a93999e2942548c52b03c92a3e6958d2d05e70bcc17c897c810f09cc04385488dfb331c24286fc94b309cc04382e0827704ec52c438d871e0e341d38054951b01dc1774a8b89a22892544cd371a16250468f820d126a083a543cc3113712a0633387070a250e1e3f783fd070d21ae21f8161043621aa4f1cbc314990b660e989e285230a44540406b80d60bec16c4a8588ba2eea528cce514a12a0e237839094c70a243dd418b9a5634b453182f905e6062a540c07105ad1bae42b86ea836703a440740ef81de06ca283c4d10a0d241e67485a51496022468785c91a46241a53fc39117d929f6396893e94f70e4423c4a7997d629c2505c4f31415131626282fe94ef11e44fb4a7599ca29446854a5b9222296a539cbb9177622c40bc864e94e3345c6028773186226e43fc8c01182e167c6698c2d19d2078c5258cbb0b461bf666786fc920f241c2b34a6f9a3e24d2218cc2d03c50156170802900a9015e218805705c11be637c85668dd709243754a6d893a1ea251fc2230e32059c1248a3f0eb611923d8c7270f6129ae3b0891101b10ed66d083b51b4524de04688268853343468f87d9126e34ca0d1c95d02c612c40d1424b8852092a534c163146313ec1d941f18e5a11f451881f094cf175c2ec494f8252048c1a24751906a142a186c32b06191b164b98915129d11864b3891b08c1189660686c5181d156e312816685370a6c2ad467d8ece1d4232ac289063e195210fc289043d119e33e84668eb32e8c3ac44fd813e154a0ccc96709d2066205cc4e9123602e2233c4fd08cd298643483350fdd1d662398a608bf31d642fc4a3b89d228ea3d3c8570ec21e9a532c8690a910536058814c8eef05fc262877694c71de40b282f59a560bd46964a618722205c41f47ef8fde1fd252fc07f0fe90536057814c91a734ac696877911a60f6a52ec4df0ab5296e3b083e494b304ac3e4464f8c9e195c0b34a578eb20f32505c08301020ff42bb8a0b0fdd29566068c16942f0264053863c8dd71bac24e841c84ff215c4b384e904fe12740848a11142a1d6c3e48129101d10d621a87c88faf04343eb4a0190d219724c9c86312fd1dc6099877102cd19e642b885a8cef19dc33c885a92f712d421347c98f8a282c3e44665896219920a4c6690ab505160a28148926f0d34680477785920bfc3bb448989120bfa2e1c2890f7d)))) (q (q (ReplayFast.packedGroup 6 0xfdc248429f92ce1c1c4b9867f09d2066c35e8979122212f405c84c310ae1d843a3846d15aa1ebc43c88b5115e13ac14f88410b21124628e82b4884310844b3445190ae171a210c97100960fd42c4845112d210844b9445184e625a44b9867f122a1c9c2f88451154222ec33185fd0fd613ac121844d14f11146139831d13c910de1768548884319fc55b43f784b6262a1acc93b0e12135a179cab712d50a2e4af8673081d09fe210896684f30924566425d880a245451741e592d21c9c3338a1882bb1e441e2414f896a219402d86d5084e257208ec5b31121043e3e8874d012a1eb2084c28911e1012e4b8804b07e625ba025c971009627e44b740ed89f215b2074c91b0ea1021e1be8a9b0371016e39685ef0cc625742f0404b809625ba026c4b312ed012e13f8971009a259c4b1897104fe25ac144804b09ce1a842ad84b50e5a03a402d855b051225ac23d83f107ea1e441e0826b04da1a5c30685af0552021c434851d07d1021e27383c30a561a641f4886f10ca219c2b088bf134610dc384824304961f1202dc47f053221a429583e88097012c4b8827f12ce258c4b5872707e20a2433683f50cce15541e083bd04d609b434b860d00b6139c36080e9086e1584437827880b709ac13684b5051218344b589dd0cda016c144860d13ba111433688690e4e1d844b188651542047433184270c7a202c4ae81a304862b0c01a8029029d016e49c87c30be209243e787cd0cce11b43ed84e10e121c0c36d85fd053e2352025c96312e209fc4b583f107de0f9c144866d0ec20fd402584b505121a5c2d7826b04da18343c8896b08f60fc4222866d0ec20fd402d82890d2e16bc135826d0c1a1e444b1896b08f60fc422283f510d2021c15489e7078614ac396886515b20b74121807710161fac3738662810f21a4432886710c60a2434b85af04d609b430683c10f2225ac23d83f1088a19b43b083f5023a021c39687610a561a64437815d09c2198c40581e5048623b41ac40878e5a1e441f883f5061e27cc42c81ad09c201643318601020209744058175129e076202dc7c304d2092412185b30e5a04042c487d708a20aa422382db0db21972025c60f08fe21a425a826900b61e34025878d0e5a12d43b0811f012e0f1438b829911720f6426084e1105e198c2d6849104b9012e02581170d32058438b8299033e26bc02c404b848625ac144847f066a1cb425a8869088a0f141ee80870e2e14ac34c865d0ada067407983f7036e20ac02589b0810f0f641ee88b905121834121896b08fe1cb425a886908f6021c39684450bde198c4ae816b09c20ecc32e81610a16186c0ce80f305e60fda043c1010c7a021c34c8a91033a21bc476894a810f0a6442c894f0b0a280202dc72d096a21a43478127049219842d988b907b2043a026c96712d616243a384e913de0fc414484450cda0fd438380b908f6135429a810901da0a2c1f882490ac2215c1f783e705121d841fa879104b60f041de86970d1e1ebc24a87ad0fc616bc43788850e161274026805b0c0228fc03980868873090c40982e0851712d40768249051621a419a868f0f821e34094872d08710a2e07682490e0e13a442b832f145a14ac24e828b044604a416e87c500ee1b9c41748f1866a23c24d7c1ad09811616051816685e70bcc02581b6892303f4449410f9122043c4d74451879a28c4331415d8ac205d439686b50a1610dc45f88550fae0574381824b08a225fc3e28663092204a40ec42798d3209e4300414f88ba053a08ec7eb023a090c16c835980520d6213fc96f04fe2fdc4b4897107ea258c4b3891b051225ac393866713ba155412d8cb31b66162418e855b15ba1b8c2798d9105560c742ad84f307e212d43338727051210fc25c891b090a331c69f83f510d2219443183c30a5615dc56c858504860e3c5f084bd0f8a368438487cf053e2b6a56ec3f10b120c742ad84b512d20fd44b5828913ba199c393843f17ee2b741f8831d0ab612d44b183f512d62a8448d85551b66096c659828913ba1c9c21f84b9090a331c69f886910ca0f0c56c8243071e202c6d08d910cc62f843f58ada95bb1f0c33d82490486286453c4adb9bba0bf41f0cd7f07c12b66144843f14f12a360c2816481d3246c27386a1151a142c06980e9096a15dc2b7852b069115561fa83f105122774393847f10d20cd455084b50cf6155456983e90a561c5a2aac55512720474331475189ce1d42569c43301aa142a4eec7270f2211fc4348335096a22ec27c85270ad922ee25a878d15a50c8606c88bb06890afe3eb853c84ff25bc4b3858904fa1d1c27489ef123625a44b888570ec20fd41f8843f12d61c1c33380b9097a0444318846d15aa1a3c13f832104b622ec4ee87ad10f2221424e8a3f02ce0afc32d807702c621d4373432192d2199c38384bd0e4e215c18d83110a560c8414788bb1172198213fc91b12d2199c1f887070b1209f41fa8417055e0c3c295827e95af11b44a44ad5954220ba283c26b0a0e18022aac7270f8624e4124866107b21552569c82f0cc6109a105cd330415188612d862095a310a410546398e5a18e2567c81d19a52b3625687c4884313a4383810883eb07d42104a1992d216f435f8a189597092438c84ad0e991ce63318738959322e41ef83d91136224c08588ba80d736846d1838f00d6) (q (ReplayFast.packedGroup 6 0xe7c4de839a89971f44265415f92ce244c0af890d04922472257c3fd02ce13d42ba4425895e14a421249f392ce244c34f44bb8976259a4f7c9630b5220e24f2c6b902cd277650387aa8977138c25d49c782ce0fac53642bd8eca0af24e0c8b712c625c432f898e936316d44898134935f19cc48984ea8f83259c33989670b6a1c140af4227844e05821c2c1ad07091a9e51b86a7088d04e609481390f8126666d48d99120a25041a68d3691032574440498f91720f124c5c405122628ba4bcc96b0a3a27524bbc5f312d5252e5d18963171e1334541404380860e522f6c96b0ce617b24a4c1e3086103ae4b78165074a03aa467c8cf12cd18ce2da86329273090c3b689c0926319cc0b185fd0b5a1ce2487c1ab01f21ce2486c6a50e6e059a484c9671236263c2fe477397d6214c603877291e3147c184421189d2215c40741e383da10ec5d689e317da08440f1896691c70d541a9869891ab25bc11f83531441231645c8262917708fc2bd4665851a023418f866483a3258c2f181d09163128445b861290f317cc1b1469d92d21ca434e411d92ce1cdc08e4877835a017c28547218e420ad2420c859063a0c822fcc97107e60d4426343ad875a2a3c0e641998332211220ec82f0bf1042e449889b02161072405c36b12dd04fe663881d027d154e4b8835306d513963e88948836713940d985528fff09cc4f2446b80fe1274515408788d6021a0a9c15312c51bf668b86fc87a3215c1e847f792e20d0c1f983ca819732cc06547dd86a225c23ecc8b112c61332387c699063a09cc18546c58f9e23043e245d987fe1762332c335061d0ebe29582b487570994332870f12e6259c33983af06ae1b143f3851d07550ebe4b3851d0e1e25cc33287d90e0a0eba3ecc1a512d11eee42b84a10a991e564b989110f290eae3f283aa8f2b17f4252475190be26b2387ca630a3a1ac44b34607865a16920b6c1130c0e05b2318c70f0c611b9e34c830a8ccb19944b98a3908c51b6648a82248ccb099414487bf0cca14ac35889668adf15d450f856e8dab215c25082ca8cdb25bc07a88fe8c63215449d890d09d91836386851d056917660c0897e8aa30874534412d825a15422ebc82313c517566d9846881d703ac47f45c7926236822c8c1130f2906ee4b48441037516165f589090861155623a89e30999072639481c8881b10341b14551824a0582291c6730e0a03ea288c28d0f75135e5f08beb158a259a07dc511143e135a048c09101f62112261cac712cd12ce60b89b8892b368c41b88770d821122245c0f7112510863fc8ab2827f334c09f41f780fa16cc0fb43f5938e181a1f0c49d0afa154209fcd17027d0c5e29188e2855f0c5c195830e853f0fd44b8406b80d625bc1f989708313290c4f4415d99d2168a0abc967091612e44fb413f9966121465d8ce90b461bf2035c06b12dd032e663848514cd01ae4b4896b00d6199c4b3406b92ce25ac0ae806b12e20fdc55b406b80d60fc44b8406b89660a7c2618297087e0574207895f12e225ac4b38ab709860a7c4b5806b087e0a5c2598c23118a12d44b18cb31bba331c24289690aaa2e8c5c88b1f032a11bc5f08967097206c45d68a4d17d6243c2188cbb199e29444fc84171a2e2fdc0478bf1180a1dcc54387f919a633a45408d230bee34fc4a0800b0b260b242d085a30b8208340658db3080a04fc4ee8585031104fe69f8db313f2105c2028967149a2f845f5890f086232ec4b484b917ee2e440d8808f17e230143b98a870ff21214663800b0b260b242d08d17096a377439388c50cf61f24434813f0fa21f2c3e782570b0a0f6c0b38695097a36440c48a890e121c0c6808157102a0f0c6d183e082bb27e44b840cb9a7e36cc68b89690e4e2fdc121811b0cc6031c43482e1055234046858d1f084224cc107406b92e212cc14f84c3052e27e4035895f087e103a035c96705e6308c259829f098625ac4fc82970bde17c410e843f082e101419a8d3f1b6617cc659896912ce12e45fb8b910362023c5f08bef180a306c54387f9090a331c0058595059216846ee88c517462eb44b187610b0a032c3c889dd02ba0c4458583d9055e1c1c4f481ed1afe12f4035846f0929032e4fc843f082e10144b4859111e60aa40654591880a25a44b388c50e0e12f412487c881971d844b380cb13d1161668b8be112ce25a43a4863113c61fdc3ff8beb1a5a34044878431155d15563ee814e896725a414f88c512d61f9c3f284b30cc612d421389991089130e4b4829f118a25ac4b984b30fce1f9433184b5084e068c24b884489671f9c45d4421884234cc042807f07b512564b484b917ee29345f58d9114e112464248a0288db0f6c69940cb8d3e1d844b384e910ae032c4248ad702cd06465f5890e8313333c5288d1712d212e45fb8b910362023c5f08bef180a306c54387f919a633a45408d230bee002c2ca82c90b42168c2dd8941041a083c49984290bb2175c0c8839103121dd468083db15110a7e14f804b12d225ac4b98911125211b4233887310e2198c522446d8cfe13aa21bc3e5101e09cc21b444d866a0234187429f92de0a7c4b5419197ee29dc4b4418984e625a44b1839115322ee45dd833513ae06240c8845d0e6a26ec22686e2884334cc3ec82f50baa176214fc42112d225c402589f90e4e25cc4b38707053e) (ReplayFast.packedGroup 6 0x136c50c89710ed60ddc462869711721644426862b018221a42b589e7060625b442b878a818324ac1248289052502d625a8201011a21a42b585650ad215744f3896d087e0a242ad84e907320d2405a8559093a25ac4b684e912da1e4425a895f12e21dac34b80c10ede2acc124843502cd08064b5851d0cd60cd429884b509fe15e429c82010ed229e413442018afa257c1fe86f5040114c621f8289103229e413487c30486092455b82d700ee1dba100c4090a61030620b80c1080a1f2c3ad84c30ac2080226dc96313da136a1bfc70709d2246c0fb42938fb6262c22986c88183105c202887a802b21f426b8b9115822e8c2378391127e25c44b38ac312d62afc56380150022030414989ad10be2894295808d0e0e12d443286a306fe2b1434440c181822892563cabf15862a2a562c76904d1109e2f78426958321f44f6896312e20fcc5604ac3801e005c029478b8d7e095c3c54ac192e2247455fc26b04da014a55bc28913052ace4b384bb08a61b8a49fcab3156e25c41358b910362257c0298967127e0bca55bc29f13da0d8a541c62f0c2e2e8c5dd8a8295670a7c4f68963123a25c4007800d0c0129b6124878b94da1e2a549c27d05f9241e3fc85a119a60cb4483458597f22f8461185848b8b171421847a989ca1f4424e87a893db25c41a8896e927f18bc30b8ba317761a120c8c60108fd014e0c889ec809f013c02982e08323182c0c84685975a278a076c95d01da058a2baca871845135e26b843118450196032806900f21a142ba4733853e1cca159c2e105b60acc434865d12d123fe14f83f30bc618f21bcc5e30be60f244b140e1896a219c4618268812f259c4b588ff012e0de44b5870712d614ac39686730bf6258c1ec809312de0d0c15a85f30cc21804070814c86f31cb44b7844b068625cc10f828904d608fc3078a2f06f20dbc330839b03560a7c07c893e91ff024c4b7844b06860fcc46a80f511fe04b41b684c690d725ac3968380843f25cc305821e818302ec060886a951b02ec16b48a7980a306a450c8a1114e25fa40accc7090a2a4a32cc97304ee2052329cbb91776194c32c897e94bf01844b3870713be13742d984d491930b9c4648a8c934709cc4d14a4987c2059a42ec07b14911c46388893b10b9292603e8a5e91f30ff454d455584ca155218ac31512e5225e2b088f91492225a183c973087e0c1a557c70312fd2ab6386896713be16d426e84d4954f087c4b94a9b8e0e27ba548c89f0c6d2a263ae833286fb0df44b14a7792e20fc453b4a7992e209941bf4a7784ca0d8a538c707109929a64b98441060d299e4b38673088d08c611889728da31d740b346138b6a184a043cbe1010d13ee27d86d093df138c2ab483992c61944312c8b70b6a20e22f4c42304890f5e1eb87e88833108c13b84450831155619888b289e3258c2f489ee86fb128427841b98fe22f8423c81ed0aaa135c4b3837d037218940c780050fb1250e4a18970942f22dc44841038202285a07fc0ff02051b4e0b1882f009911765dd8bb9181a303c31286d308b9291e394896a8e67247439983628f5328f43d441038206111a054c3e90ae202a40b342ff8efe0bfa0b2c62502c921b6225886c943721a418744338866035421641c990ca072206cc0d9068a211c0b34245887e091218ac43f0629181613e860488c7118c4b547bb8d621c542748a1b0f75118e33984628387258c250827a82cb12e40c789690006070c0b2441b80fe01ec4b18783093e106a0c8c96717c20642522c95f0ce607aa521c967122a13a429a423984720b9c16d4a3f91720a7c1e54a31843a2a9a516c249059914f612b853c805709b4015448b81fa122a50cc79106ed17e645c85f893f722dc31949dd947a1eb24e4c3d90fed21364b384e31099029641780a48e971f443a549b584fa262a4ccc24313691f564b783430fa91dae4b882650a2d06de03b84ff036d1706417876a8acf342c69285c1011217244cc8566882725cc4fd84129293258c32884f0922f1c9c1c044ed90ae245c45a871109d923164b883f306a20f2a420c97106aa0d8a41fc25b064d20ce26e8556866727743d741b5866606d239cc1ed0e711fc6419883f12c51f8e1a8896e84df21a4137826883bb07745dc808f03622e445c789c91775042e14687f08157147c05540a5814a042a346c31f108118fe125824910ce18fa2d5c68d0b55021e04389668373078c0dc42018e7e1f8a0f1c20103c522f6100894888d701f4235427980fa09e20fbc08503ed20663c88308870b20641c2486f87b22312291c52312d51836306896a809b17c40264591956e25aa193c59112e107d619381f48fc32afc4b94631958225ca310caad12e50d661ac896a88a311444b640e981d225b226dc62112e10d6e1ad819d10dd0c1e4b98307081d12964b984db148e129229bc53712d10cde19b897284cf22f4318403d84ce00f207dc0fb12d5119e3f0846693871f84518434990be0d222aac55510f90c6612d83188037006c00c87d8803f007c00e87d88fbb25bc3ee81ca8ddf0fa43c286df0dde14d24d1c24f134526f6121876d0af625ba4c3c4a712dd252e2fe873712c1157e4c386d109ba157c2ab491d92e20d8c4e1850288a726a42294759825a0dda39cc759129516e63c181d48b4f1e444c745758b72169c39c439b92de))) (q (ReplayFast.packedGroup 6 0x25a44b587270f1a258c0e885e30e0a03ec14c81a110be1d5c39f436587b2279a123c96f048a0a241a880010f16182c0cf819d0f1a25bc0008247053e0d944b58967051225dc32f802312c6074429188d906122a2c43485150d1d0d9641883d90726258a123c96b12ce0a243c6896f06a2000448e887906ca140c4b181d1004622e4382852311b20c245458869083619bc25a81670492091a28ac66f0491091e3b387c682b30a244b78351000227b44a1838312de0a24000875912de0fcc1a8853d12c60a2421f896b0bc61c9c122895f0f1a259c4ee870503a2236447688e111de204438082490eae145439f82430ece14b448081670d1e056451f824693db25a41c182450f1627b23acc3510f1616bc0cf8758944718043ac49ed833e1d624f3c11f106107460e889628f63178c3d841d18e0a07421c1c06700de01e42028423070619e24a1c96f06a2096c4a1896712ee23a64b586730b2103ee47088e901f51cae3958a6a82af055c06549e38d2e2a2a497c96b0ce617ea401c72910050eae1d5803d12c51ace1ab8253125e25c2209c405082514d629a84d50d66155a1e6c7570799273634c8826914f12d4453864c88071474201481790ae296a1c0c38112d500964b183d90049152e58f854b102d26966d088a91b450f3e1ef83ce8853345c214493f82ba125c2d1471f8126086226bc1ed09ae2e4219ec24108960cf44e6458b9746162a2efcab1127e125e2ef8cce8737259c4b684e9122a127424b813286f325b43f38a5486cf09944b7844b06f225cc1a1824107361a8c1b3871e86f325ac28e896f07e20d0c13289a512de25ac39683f104ca0de415a870512cd269648e8962902f29fc40b847486fb258c45b837c930317bc4d246c792e218041bb42df8aee1b1c16f41ed83da278c5268981018110c65f0843112cd19be39684b50cdd10c64e5843109722fe453d49dd8cce231a4eac7d914f5208e58f884308e51d164f1882303290e6e4b783f107351c3645b874487031c341c046398be218e247dc41712ce10142da88fa938b08fc10f44c989921e0a38ac6ef10a507c64b585f103e1070e38a81c2937312d4137448192d21c9c24049b7905e189a4d7c3f302d926a660084b2932f22fc1ad497d93521104287441d883a058a33cc67912d9223e446888f059506560ca89e3149a260455a458b83162eb452684d717222ad20c4c96d0ec2246c0c4858888f3162c23c47ff8d161bbc2c988530ffd04860c58120927f33ac527491999d62a022d1cceb0b4520766748a808ff3207466a43038ff20c0a481c7f919a9232660c89b88863306421841dd83ba2fba3f8c1dd17e1002e0ee800a811f023c5f746ef811e2fc2345c08f001511de3f8847688eb1fc45f641ed83da11d221dc1ed087506560ca84748b3b22e414f850283c709cc2ce408783c6021a337c0d50ddd16ae34585aa8cd719bc33541eb83d625ca02ec05d119123de0308aac87af0d0c1eb40d981b225b22e0c0790b81233e511896a8a7b14f44b848cd80de297a2f4c2770bd120fe48c89028b3f20fc4b842ef866a0bba287c9af12e509e603d827889ef13dc28745598fce167a032c87300c909be14f826e809b1e3c026407d80fa1562453c3e90205184e2f187830c2521f6171816290172f8437644798b2611e23ffca87136d11e623c89b68317065421d418792d22fdc25c88a6830b062c0c28187151d146e4b588f711de146c28e85ef08f9146e4b588450a3617c23e1c96709d2233a280c50112c51e2e34b85ae87ab178c2f983d512c51dbe08b89d9032108de12d82368a5b217c18740d7819a035c296475b849227745364739866a0f0a39ac31d0ffd157e2af81628e1725ac3318590864f25c41f983268e0314ac15a46af9a2e1dfa178c2f112e5091614482448a7b0f6408984c6835b25a416687270a79017e0d6805f1366259a32bc9670e162332287c4e70d8220d428743b597722eec00d83b50cad1a8e4b98289082d13ae4d4843f09d51a162f984c68d071c1c2748a2a8ce3005c007801312e60fb410f466b8bde1c020f3c9690e6a16fc0f3461592be27544b3459f8d0629722cec26b0c021a6402f805889cb215c27244139226104a232c75d08ca2124176896c8af335fc6c18a52879f096c1e7427584d609d22b2c95f0b22259a24cc96300ce018445b849912911566042899685e30d44534419383260bc21f2c96d00961d941f2453186ae202a26dc335050e0c2226bcba3099a1a1223cc773150d07ae30581ea88df0f9c1f7897c882b10144898414886b1ce423c440786ae26a420383368733259c33886ae87230c7437343038b3a167c2ef8cd2840310fc4e2401592ce25c400a8b1f032a21f426b896b15322e441008963002a2c7c0ca887d060508065d1820108de0e4426d85ef150625ac3a4872d177614741cc843489b7257c2c8443592d61cb41248abf051211fc177868f09f220ba1ccc95f0ff618542c84303957e044c1bb896e85e72f843b94015802a25ba149c86905120642100c9671722258c43e846f0b0a11741c84015802a257c4b585f305e6259a060c1ed08dd005600a8966816b13fc4328578802b00540f68b0b011a289405a89690d2e25c205ac0b50e0e25aa05aca47002a07b4585808d127e27b44b1895f016a00540f68b0b127e27b44b1895f12d6) (q (ReplayFast.packedGroup 6 0x25b46818cc70d2e0d342d08187065a2a1c2d289eb01122ac46918d371282245c6118b9103da091c6d98602882f1d7c21640818a3a020420d437b9a2e17da1b0c37b06c2105a16cc331007a0b622fbc5f7092e348a36ccd170b761694691834d1a020ba224bc81d092e2462296c8570a5a13f235ec5c7134a25fa357cda11b46171c3bd8a29106e22ac45487fd05d612ac5308a090a9118a66638acf0c5119de39480ec819303244dd466f8fce2a82324c273066a26ea03ecc0f00fa3032162c2c50989159e4b6831d070a0aec15e44c58786024c0c84263916e25bc386826307520d0c336409592de044c4bb89630e0a0254258812d8896044c4b185b50e0a25dc489867311aa04b40b585fd0ace1f0422388b70a020d0c086866d02ce0ea426242bd870a0af44fd4629890a2ac215bc2b70fed094e129861d91c6209a30ac3df04b6209c47187e88a7b25c41f983430a79175e2eb81ec88db29ec23645f59bba345c6c8820f0dfa24cc6bf8d330cb217d2214c4291265182e4b68d03069a27d2301cddd12da1abc499820512de19642bc45d98dde0bcc2ba446d93ee032a17bcda11b46171c41b88a90b0d026e6c88d0b133a347c23640958136025417b456b87e60f3e1a883ce82af2e440ab45678e0a22dc2da852e8a331c0c38e86bd0a31154645c88c48a97203431b452f92c204d448643cf82260f3a236c941120a083c37c89330ef611b2296c4e50eaa21d2100c9710a5a08044af86670ce6276c11e89688a5b25c431182008a2b005465d44c58eba2272246c33104ca0cba239caa5086111864bb8113037d117e5d6874488af221444483328837020c47c43ff8ce625ca067cbf9019d0fee38a87ff150e241a1d8c0ff0d4a059a1d3c46100290a4653f8290846325cc1a88230871b02e413f8a30805b0994016438784fe1baa1c1ca51123101764b687df00b90a465fc8c0105222322174ccbb05d10df62588550819f29fc067436594fe2a9219dc8450e8d0ba63fc85de85cb1a5c20c429197c229ea130c96d1a06159a0dfc1bf12c5091e3838be1109a2fac4c28ab90ced08064b8835108ad06fe2da837c835b25c41a587d2834325cc21f8351082d065e2628db308bd064e26e819a83031e341e6417385120c420b0c7e51222254a0acc72d0c9904865d18b1f1616210c239854a81f72c2c421812081cb192424640d381b20b52067cc010861033624d8d171a3d017636c896c80832ee45dd899503261f6201fc707106500be0c38be30ee500b64b883fb123900962118a2e801329c44b34007870625bc21f8289000209144af824712d201044b3805d066a001c47088e711ca235c49488c712c600241ec896f06a20e9c07286f704860a443da81aa80130024016824311e60a4420f86010cbe26ec01780250e3612ea016c78d0fd500264b488e712d61c9c3c687eb12d224a419a896712de10fc144835104861d9c301829100ee18040cb803f02ce03340d5400780ba0cd41238969051225bc21f804112d61c9c12289670f1a03ec00385ed11de1faa003c24700ba0a244b7843f048a0cd44b4835112d61c9c4b3895f12c60f6400380090d8200b429b807705ae0e3c342891f11b21c1c408400992de001c1d38289087e0914123804100ba0cd407d895f12ce25a44b587270d92250c1248008819b000c02a400992d61c9c4b3895f0f1a0f343ab89130fd623bc28d896d04021c1c19986150006289c446852d019a0ec2003c78d048e010402e828912de10fc122833501f6001c4af835112d6002414f826101f215ac2404009928625bc122895f0082259c1238969051210fc4b587270d921e3402e833501f6244c0048249000e09e40b380d30f8a18a42408077104a033c16e40d38f1a25ac393895f10e2196c477891e819f1d3c3c68465110e0cca066c52f022100264b387071021001e4b7824512be259c4b48289087e0d444b587270d920cd416681ad0f9e1f3412b824901f214dc06980cd005a01dc06782d7000e257c0ac896307b214dc069896912d61c9c4b3835107520e3c3428359123e236449e881103022aba003c261053e19ec00486290c3a0d6400385d907fe222c299415992d225ac39389670bda23640df40fb92ce25a44af896f06a2090c3b6876705220b5c3008077007e14dc1ca81ab0dea000c1c6405d92ce01744b6851b0eaa114202ec96f048a259c4af805d12ee164202ec24712d225bc21f800112d61c9c122896712be05643c6833b130e06844af8967130e0e4c1ec84b512d225ac393843f05120d4418e818300ba1f2c3e882570d2a238446b80fb0a56286c0b0887b088e0354204824881f725ac269817301f5017625a87c90d1e1d3412182e100520f0c17482e50d3200bc1e5815300ba11ba0d0c7070a3a17ac46c88e10d9228543e4868f0ece068449c433b8726258a0d0c077070d05863848703067503ee384833a8083091c4b4896f05120d444b58041066a06844b183d90cc2259c4b5870711e22af2020c24712d225ac393896f048a0584020896701f614ac418892f11f905864b3824712d225ac393896f048a000407d80270a560584497836512c506864b4896b0bc6259c4b587270e0a1c0451240fb896a091c4b4896b0e4e25bc122895f02b2250c3c683510aba03ec1ec891d0cc21cf433d878702021d9c28e80a881f7) (ReplayFast.packedGroup 6 0x4d64b487050ce6245a078c5c7134a073c17b40c99966331c2428420817b00fc23180bb92de25c44b18113007e02ec4e48d7f1a7e03244b6834d1a2e340c00280bd013612146638cb318462e440d88079163e06543778187150e27ac5588d231a6e2504482896909722fdc34585950592168419685a5011236cc49d893d1b2236642e7896d04e625a439486731a2e147450586af1b5211a40bf89f303d2091c17f40c992d200fc33780c90b121f944c086d2819325c4002896f0192238c4b48963017a0c7403c827312b6286c394851d10ae0dfc505875b0a761932077c3ab03a61efa064c96912e200144b78963017a044c1f983cb06d622e43c880c90e5214741bf8a0b0dd503264b8800512de258c01f80bb017a0dac3c8811307e60f2c45c807912d21ca4339858906fe1bac46f86e2817b044c30a40bb8bd625a204dc27314ee0cc413288e3062500fe4b8803f12e625bc14486310fc22354511403f92d2199c01f85e30b2101a665d8814807f258c4b8897312de0fcc1e7897312de25c44b18113007e0a2433887e10d8d00fe659897112e625bc1a88b9103621a2c611896917ee12e42ca82c9007e331c24285a100d235fc69f862117c200540478cbb030e205454389eb02ba0dec36c81fd128202ec0348d7f1a7e32cc4b9897112de0d443108015197600fc40a8cc718462e440d88be1011e061c54389eb06f625044828d17092e348c242868b17ee25a425c8595059216840ae86d903fa258c0898551143237740028db30af224cc05e8d3f1afe377468b8857011a0d0439c8d01013502f625a80bd1a5634b44278090817b34cc68f8d0b1a02147440a837b128225a4394834d0bea1dec3fd86ea817736cc301409186fe1baa03cc08d0e7101a64b7897112c6044c4e4403f92e225cc2e18004806f0f740fa4005800a00dc4b6891510ae00fc3b08378807f001401b896d122a13a433983170cf201e43854037800a0e4c01b84dd00de01840b5806916162e440f6897112c6044c1a6851d12de0fcc00286731a7e10ec3838c231a2e020401f857d0afe160405d893d1276167c6d9853d196635fc4898837012200144b78963017614f4489893b127a147401b803f0b0215f404084dd0ce61c1c394829b09f207dc15a88df11d60ff431586bb0d8622bc548409192d2112c07a84850122244c040897107e6090453b8265072e0d5c1e3854a8123331c05e8ddb0e8618b431780910a3a0fcc3c8826d12a21a1429a88b90eba1f2c19940918a620f1c2a58637072e22846c8824304920ff41fd82690f9204d468180910abd02f608989970d8d02ee28e80050ce61c1c269403792de25c44b1811307e600143398081122614f42cf80f1000a03bc05d86730e1634fc4b78963000a14f46bf834d1a2e25c4132848518462c2c5c881ed08761ffc38a8a8707e6167c6598303198e27ac0ae85a501121e446d9893b127a244c0408969022605dc28e86730e0e01e443880bd1bb61d0c317813f04ca1e4425a815101ea112c13983f3066a275c10a89bd100e09e40b68167006e05ec064413f83f2033c65d881506f62504482857912661dfc2748857099e14b46c882f7027d03c629883c70e161d5c402878d04920cca077c51d000a19cc38384d281772c2c21d868b172207b4377897112c6044c139834d108614744b783f3000a19cc69f8c231a2e12e42f5872901f624ec6d9853d0b3e35fc6598913010202ec58f847501e20ddc29883c71bb60b9c4348331198e1214357885d0c6e36440e68d0309d2215c077870b027a0582173c96312e2044c4b780f107e60f1c00285310b3e020429e891304e61474339870713e20f8438588050f1a2002078c97101020014383851d0e520ad4339879104ca03c407784b5017d03c669f896f12c614f44b883f30bd6167c1328c2301762c7c002893b0a3a09cc04080fb0e521abc3c88db3097219cc3858d7f069a345c6598b0b08762e440f686ef108611d466384851a061a2c489897112c6044c28e86730e0e21c405e8ddb1b22073205fc70b0c5e054205ec7570aa2201450a8332817725c44b1811304e625bc1f98335063209cc19a896f13ae258c4b8826b01761c1c00286730a3a020439482b510be0f8425a862f0e1625c413287910ce605444f9816681770c3c05f80bd017613442a480f105ce26ba18cc3090aa62104268428b8b6a244c38388b7093213c406241518f961d9c3e240fb927a1caa002c70712e225cc144851d12de0d4423d80050ad6258c435400592e225cc144896f062a1c1c0a88b0b0876001458f80fb0bae1bbc611897112de2f8423c8773150e32cc181808112e60a240d0840506a211ec18a851d1a7e1ca46d98623118a0ddc53b88b90f222afc6638acf197612140ae8ccf0db229441bd8941041a0e1c301415192d21a5c230837681df1c1c274885706fe2532002c97112e60a2419a896f062a00144b8897306a20a2421f828b063215ac4b6896309d223ea002c0ef0a3a0012077c96901de22ec4f1400598462c2c21d868b12e225bc5f0808f0b2632cc164848512e60d44144843f05161c1c0d0840509760c5419a8d3f1a2e106c4b881a1080a25cc1a8843f05161c1c32c896d09d21ac42518857098613f450889630ac20014501811307b20fd40a8441b9afe11842a887db143229b4375855513e2))))) (q (q (q (ReplayFast.packedGroup 6 0x144a01dc96f12da00940488441007604bc43f403b804a04b44b783f301220944121896d088226d4012811300a219d407a816d000a1e44132869714d20f3401d8707021904be34b8604825b25bc0898376824b2194134403b800a219413580910d2e25b44b785610b5a0d6c300869902d600ec0b18077084904360028125096212ac171810c824b111c00283cd10ca05c43e887cb04ae14bc3678873036e06ec4ae81e0821b17f429740258122009400289c312c61c142da8499025a25bc1f980051386246c4b187050b6a12643ee810d06e20ea41b6870d0bfa0494517410d800a04340c4412d92e617f40b7412593b61fda012c091025a25b40128273000a25b44b1838512de0c7415d82b7024a0b12096c96d12de0fcc4b187050b6a126445b8091021a25cc096896d021a1e444b98005079a258c09782e30ca104be4b18705037d04b620683630dfe04b2086c96f0cea0fcc4b188b70b6a1c144da84470d4a04344b789b512c616d4382867504fa1a942238441000a1e4434b840f079a23dc097410d881a140437f810d0da225bc1f985b5136a072c4658a1682e7139c27a869b01be15ba0b8c8650f8d05be4b780050fbe16d448d897d04c505b600287350311057e12d8326825f12644b188b7129217f424f89a0817f0b8c385402b8f1e097c124802a81771e444d6409192d20244097896901221ca44b783f30cce001405f87910f1a1e3c0af8791063a14ac29387170176256a0afc623039228641b18841096e25cc47182190c220b8c41c40bf92de024405f89690e52001427f88650cce1c1c28e88610d6e14e429d853f0eb61afc0cd412f8a3a25b448d8729000a13fc43288030ae614e429d853f06fe1a0c1118416817f25a4394800509fe0fcc333825b017e14ac293852904261c5c05d40bf8c460f5c10089730b3e1a7435983c712c626c451a40bb850225cc49485fd0a1d02464b48667000a02444b989290176267c438887308ce1b4a05dc07912d9024605d896f017e044c50c85f912d2001409780910f4e14ec27b412f80f225b205fc0bf0176258c45b87610da902fe03c896c8177023441340b59bba25cc4b68d9112de0984183851510290256255857d016901ce4b48bf7097226a2012c97304fa0092028c8b9079500fe13584da8057124c3d5400592e2001405d805112da25bc03988e307860d0c1ab802b007e09cc07a844b07e6025416083970f8202fa04ac96d063a0af2039c0bb000a01444b6831d04e600ac382897111aa00fc48985b500e6049409786990a46286c49e893b12b602540af8a6680e700ac01f805112da001418e82730e0a19cc0398a1b0a5621aa039c02b007e02ec4b8896f07e601cc49d893d0e0a244c2da8a6704960d8c3c8844b131226620afc24b080102fe2da891312da09cc2b3896105d6236a039c5230bc5014601f802b0b6a02ec4b8896f0896014448a8705093224241314051807e245401580bb12de112c4b8805106ae16d4131405192e2044c015803f0e0a25bc1f985b5098e21bc1a38908805702ec4b888d51b2225bc225803f0ce600146118d1712c62e4408981b10d16244c69f8db30a7a18540b68d7f1966331c242802b12da340c1a6827300f22c7c0ca86ef0b260b242d0832d0b4a0224028835106aa376c3878601077e01cc5f08773150e03246918d371282241437c8da11b460e241db82db02de0bac12788db0062195a028c03f02f634fc4b789630a7a35fc015896d069a345c6818971000a02ec0b681130c2a12146638c2319662e440d8868b00f22c7c0ca86ef0b260b242d0832d0b4a02241f9844b1b6624ec49e891301ea26243368051098e24740b9824311722f843b98a870192348c69b8941120a1cb425a86c5017e376c476869703c60d6c06d8561115a22ac45484b50ce61c1c2c887fd0c32057a05fcb1f032a2fac4b682731b22345c10786f91266368c3bf88ab102a059465d89cb18022fe428e87fb0d5d00ae4b88005017625bc4b1803f02fe0d5405f8b1f00ea0cd4015807910da05ac0bb40bf92e2001405d896f11aa00fc0bf835512c61d840b68113198e14f46bf8db312262e446c88c231a2e06540b888310c0205ac0bb8c23172206540028971007e02ec4b789630226345c6c888d5122636cc29e8d7f02da331c3b0817f02e220c41aa860102d609b40e9879111c619cc18e8079143612d4396859104fe02fc20141779226013427481a482e32e440d886ef06a2376c471835506ae258c0898615090a32cc1f9844b02ee34fc34588b907ba0f4c1df870f05320c3468083290382280401a8be117d60eb44b1817103e61a1a0bfc00512de25c405d83f3089600fc0bd866d12c6044c26387610a7a244c45c8693123a185449d8761122606d439687910ec201e40bf41b5809a13a442b8379034b02e433c417f8ce61c1c28e8a430c7e0cca0bdc03f0ce625e20bbc217036904d6383813482e71e4448e416d91aa112c12081a506aa0b620b0c93b0f3e20fa09fc96d063a09cc1a5842307c60b940ce81730e1e182411682c1057104d6274885708d502f612189a2817702ec01f80bd12da00142da891312e209cc4b783f3116e0d1c09a80bb017a25b401f870504e600144b8896f063a0e1423082b6826b04d42958527078617f4062856711320da417582c3058203e41cb87c111b5) (q (ReplayFast.packedGroup 6 0xd442098315087e23bc47688e1142a0a3c4bb80d6851f259c4b58707075625a43338727051d035e4b489810e4e199c38381490e1620bc3f5865b072e090c5308a8d01ad0eae28e896a852f259c4b880f50b120a5c18a896e8753259c4b7876b14f225dc1b641158b66258408a8737141e14ca1d3c9f708ba077a04ac473099a11745c88094848b128438382450bd210144b684e910ae0f444a2885a873723344a54295830201344c08295085e1b4a1bec96b12ce0df43398978872f12d428e8757066628fc34787c902a224e403b8a3480bb25b442b805c87171f2c12483fd13dd05c624e817081eb25b427480f48713101413f43878a3a2a72105c34d04150e1668b834d07150df64b88289062a25ba1bbc0f708550dc660085c48387070c4b1436d8c4a258a1b4c2811afd0d8e1f58a89138d0d561a68a8486a70d342db4107820e2aea1a0c75114d903d64b6851b01e90cde32285b10bc622c2193c9030bbd080628e832683f707ec10041718afa05c2193c729141505c625584ca81af0ff42ab817101ae292218cc79106110c4e1a58a2e861b09f415689ac83cf079c4b443079a3e121453a42ff811e06d2100cd171a160dec10042f786860fc4132891c85cf0a343ef888283cf1a040f342d996160b62172cb0b1045084e0648cb3198e27ac68b8485005632ec0e3837b1a1636846d1877b1282347c41688d304250b6658f884308690b161fb8970858724ec27642c181820e4c5c842bd866a10da04cc09902cd0aee42b849d0f5228043c880d48403347c10041d39b06074c14581a303d220ec0bf42b99b22081215bcd7f04090a6e2fe865a843308644b7428b9b22173210ccd9104310a0e0f0899085030b4c4b741d784b6075a131c9cb0055098621d84d684af1fc442942519a020322123ccc7196627ac0158246849b110c4e5424799761b641bd82048403082c0fe8200842727f42db89350112360c2e68d951b56084a116c869078508662e68a94812b02544e541cf839e059a10bc5c7134a03c44bf87230ae505de0bb8216838f2b3c65d86d9199e022452885c906f6071a10ac5c90429084e0bd8212842f05cc0f4421582f636a4109c21303d107de2e681f6838f05ec4a081c703d1084e23481728423216418541c7838e05ca0e5cd830395083e66384850b4108160448941040317244fe81f7834636a40f4846902fd05f6699817c83eb17946d341e1840a172a0e9c2051b35073648285ca839724146cd41c19a4a34e20dfcd230b7506ee6918d38836f1a2c2ca400b801616520dac68b0b25069600585928347376c2e8417f9bb612220bdcddd0ba105de6ee856282e73774244417190be0c3a04dc09b12e105be382861282db257c1d3416980de26da0b0ca070735057e009871e828f0d443c5410d821a25aa01ec03d12d503ee07d896a825b245c4b54105952625ca07ac81712d903be396866a81d301bc2e040d5906225c204ac477012307b423a40698f021d0201dc7290a3a0252012c02512e100b619685b6805732cc0344025804a00b401d802b12de0d54077403b868625ba015c4b5004a00b401d800512e625bc471835507e61f7c1ab88651386246c04880d502de1d844b1811302be0f1c3658a1d083a05a4015821901d10356012802d007600144b9867306ae246c252893b133e249449087df02da1e443b080f5000a270c52b86630ce6219448d8703007a14a44ae8065126216b431a817301a903d614180f50e9a22bc0a3889a81eb1d8448d823b042103563a58718807b1c0c390403b804a0d444b7402d92da0094002896f06a20d541a188e312e600ec1328219007a00b201dc02512de25b41aa83530e1e25bc012835112e6244c4b6867506860d541ab80050f2218041e6816b01aa00ec25884ab0e0e058c2d6852e807700944b7835106ae00ec0028973122603d201dc02512de0d444b980050f220f340b6886502e21f443e5803b0b5a16cc4ae84ae807700144b6896f0cea00941a889730f2205b41ab834302e2244c01d84a481ab12d4002896f004a0d444b9879106ae244c082800512da25bc33a802506a225cc3c883cd06aa18040b5816d10ca0d5c48984a506861f2c3d180d5007504160b880f5903e20a419b40d58b5a16cc4ae81a30dca02a201dc93d1276092c3e88005079a2194489835712c200ec50f895d0dbe1bc434d824d01aa041412f403b800a24f449d824b0f9a244c01d88a10e06299a01dc7cb10ca02a412486d70d4900b64b182e305150096012802d004a25bc1b5803b000a04b40b6802512de044c1f980510ec202443c88a570a7a03d44e184b1025e0df207ac0f50486288207ac00513861d84089896f07e6014452b817701ea246c0b086930df505de294895d025f17f450e412d804a25bc1f9809112e609441b5826d138900ee383812d004a25bc002803b06d625cc3c883cd0b5a16cc4ae8177096221f2096c091004a25bc01d836b005a044c1f98051025e04b41218a20825b00143c8896f0a7a25cc489896d0cea05c43e8852f000a0f344b6896f0cea21cc4ae810d025905de048802512de00141b5816d005a1e440b082431441058643281710f9602a4396412f804a25bc002803b12e6044c1f9853d122601444b68675096212ac17185fd0a5d04b63e587d11226111c486824b02c22242086c93d0e62) (ReplayFast.packedGroup 6 0x2e66118ab9197600ac1bd8be1097a091452580b881df0194663848519662c2c21d80a1172207b437781b512d6006c19a829704e6275c4b380050122121c2cd85a100ba2e8c060801f09720d3468b89631a062f840048a4b051e0cb406485a50e4a34fc19a827313ae28a45258db31a2e364412289bf005611cc61140b988da10a2048cb9116162e8c06081ed12c629fc0408a4a80cb006c050809d12c5006e00f896b00ba25cc28e89671302013400d885706fe156442280650211006e6c8801a80cb058c417829a80370a5c68b834d0036331c6598b0b087602845c881ed0dde06d458f88430122121c2cd84850b42340c19685a5003e09cc4b5851d0e52259c040805d12e6021c0328db303f2258c69f8c23150e03243928245137e00ac5f08094803725ac4b3805d12e60a5c0028db3003e26045d1851d0e5202044898cb3161610ec0508b9103da1bbc0da8b1f10860244243859b04e60d3433f8d1712c634fc132833107e2090417b84b50622247461185911afe02e41ab8a870be20c0c6c8801b19761fe449f85a5040a1c941748d030542211427582b28037024455c801b117902e6514883705d615f416f4087921622d438840659b42368c3bd86af1156219c3f7401f92d601744b989670e0e19cc489804d010e25bc139896900ca01d419a896b052e259c026805d12e61524176801f01720cea00fcd91069a0a5c68b801f161602845c881ed08761c544b58967000a2e8c0608065066a09cc4eb89690896201c3ec82911a0603243928485198e32cc37781b50b3616844f5815d0b4a34fc4a0820d17f22f845f58c0100ba36cc4b18081145207dc4df802b0b8a308a043c96d041213a42d6869080cb25ac4b3804d00ba25cc48987070a3a01944b5896700ba25cc00f80e112de0a5c4b4896b12ce001428e872d010209cc0ef8cb3161602845c88bf917462c7c42180871976007c66381ed08761c540908c0117c20b6446489eb00560dec68b834d090a1bbc0da859b0b4205742d28d3f1282083402e8db3137e36440fb406592da082442b82c30ec213a4077887300ca16b408489e9127a211c09e8387115e2272070c4b50a3a0134339870710ae0b0c2748219017221144a38847025203841c388c10d8a04e43c6855e810f06e43ba808683bf28a441b806d05d62994254401f92ce01744b98969003e077c4b4801f052e0cf44b741df92da1624173896e803f0cc4132829712d6259c0028ba300ba25cc339870719662c2c21d80a1172207b437781b50e2a166c5fc896912c62c7c421851d0102155435c8c23150e007c3a1830319761fe42f785f10be624fc10486d904e60c444b78273069a20dc6d9833104ca32cc22583f104820f2436e801b1afe0a840ef8d031b2207ea14ec88f126a12741ed429792ce25ac02e8973030219cc05f428f89662f84552409d867209941f8809c814301744b98392813b0cbc48e809d014225420bec17d03ed07be4888761108a137c1bc81ef12a909164a0820d03ef29cc0fb40959616210c04a401f97f22c2c0f68b1f03f202441b8401b8036007c4d1421989d2245429a420992da21142c441998b661f5c223416192da06642c441578d7a091a099cb1f161610ec5d1826102421bbc2438073157232cc65d8cc713d600ac1bd89411afe12144b484b9161610ec5fb81b705920c0c0ae86d90112210c68b824713fa0ed414581a303d205fc2348dab1b2a360c4df84290f76055a078c309065e03c208ac33104ca123418480f1851a162202ec0f100ba259c4b5837d026604540f2816111b228e44b7844104fe18144b6416192ce0df44b5805d01e204cc08a8aa703c90456002828908f6045446c88ef12e208241f1827f12d904564ff811512d904ce078834b12e104561c4841081e3259c4b5805d06fa0a24078897106a225ba078c41508f625c407888ed022903c618a896e80bb25bc078837d12e2259c4b587070266058410c85e900b9086628e896a80bb25b402e84e910ae13f20b0c97101e20d2c310896e82670d2c3838005051211ec10c88d911de082420c896d08a205842748857062e1f0c1e887550a9a153c099866302c61ba41bb421985120c544b742098e0e25a43938209069614741ea82b48413001c026896f06960a2423d87070bd209144b6896309d2215c3e18a4302c204cc1ec83e50b561534342837710e903c64b3896b06fa082451c80f1043108f603d8083142508660c082e30e150826147896712e203c40c4827d047a25ba084c08113c903c64b7896b12ce0a5c1be8289051e11144ab8971047a23bc0788289047a03d41a885af148a070c2228707156e042419a8243053a0a9c18880bb0a0e1fac0ba811706b61b4c26e88be81e3364438380f505120d44522851d142a00145f0834d1a7e36cc49d88ef127a2e8c2228d7f163e0b9407880f513020524369882f11d225dc1cb40f197f223a468b8485198e32cc585843b000a098437781b50ee6166c2d08beb1802210c21a88c913d605742d2808903862e8c2f18c231722025465d802b06f625044fe828b074e032c2148d83043236541048dab0bb61ddc6818da510ae03c4267429792ce070c3b5896e851f25bc147829704fa25ac4b3896912e20a5418a43a9957a12b4317874c851f25bc4b4896b12ce0eac14b827d0752199c4b8870706fa))) (q (ReplayFast.packedGroup 6 0x19627c8546804f259c4b5897300360284032896f12ce25ac00f804d0e0e006c4af802710d20cd4040851d0e5a1d0c25a838b12561fd42f785f30f8e129c3b38d7f01da03ea013c97312ce25ac0028273069a01946c8896f003e12146638b0b0876098437781b51966308c16485a11a7e2e8c68b87070036257c0438db301de2fe412b8a8713d605742d2808318462c2c4b3896b000a09845d180ef04ae2a1c5fc801f12e625c44898273069a25bc032844b1b221c1c00d895f0a3e009c08a8d7f05a609d432f84a7047a285404a857b152e090c13c80ac81070c3c42f87a917c22fac60080810a3a1d0c25a810d01c220dc08a85f31a0602546bf84a70192008404140a1809a1c1c4af8160812b2c2c4b3896b000a09845f08beb1a2e007c2428cc708761bbc0da8cb318460b242d089eb02ba16944b98db317462c7c17282d910860e4c07080951722340c01583a70141045600f8485198e2c2c21d896712d6001413086ef036a32cc61182c90b422e8c12b8a8713d605744b98db3122609cc4b7844b1b2234fc383801b12be03ec4eb88070fb22f8411e8beb1452091c160847281f7007c2428cc7161610ec4b3896b000a098437781b51966308c16485a11746095c54389eb02ba2fe46d982731b2225bc69f812105ca02043968c0103be171412340ef92ce25ac002801f1b6609cc1a680651b2225bc2428cc7161610ec13086ef036a32cc61182c90b4234fc68b87070036257c0d780ef0a92090c07d897312ce25ac139896f003601940d7854905d603bc11f8243003e25c4489870712be147c013865f015635fc2538279027a285405640fb861e217c15087a91a062f8409e8837065a1dcc124816714da169454384650192221c01082b6815b059c3ae8465110e0cca055c01f090a331c585843b12ce25ac00282610dde06d46598c230592168400d895f0e4e17ec0488487150e27ac0ae8ba3172203044b7844b04e606bc11c87d91b66364469f870717c204f42398a29048d01964b3896b12e625a4032896712d600146d9801f12e236444b78d3f18461c1c00d895f10d20cd4099851d0e8612d41c583d9068602b2032c06512d61474055897312ce25ac002801f12d225c4139830f10be345c2428cc7161610ec13086ef036a32cc61182c90b4200bc54389eb02ba0d342d28db30e4e36444b78d3f0e0e006c4af85fb157a03ec0a283d906861a140ab89d701222ae465d802b06f604544df82ad00d5055e4b3891312d6021c4b88707040212d41c58a6d0f0e22bc44688630d86299a056c7870d0902ae4b3896b12e625a44b8816900ca345c00f8485198e2c2c21d896712d6001413086ef036a32cc61182c90b4200bc54389eb02ba0d342d282731746006c4af89690e4e147c2fd8b9101821c1c55e80271b6625c425c8bf71b2225bc69f815704da25440a283d90d0a02ac4eb8091157232ec015837b022a26fc214806b019608bc4fb8be113a902ae00d8027015602b40d4895f034d055e4b58967000a1c1c4b48abd0be625cc00d895f09a624ec07d87270bf6007c2428cc7161610ec13086ef036a32cc61182c90b4200bc54389eb02ba36cc4b88d9112de34fc06a89f111720f645368d7f02f22a6c048858f0b1a2ae40ab416992d6259c002870712d2147c55e85f31b6636444b78d3f1846007c19a8305097e04ca0a2c97312ce244c4b5800504e61c1c00d895f09a624ec4b480fb0e4e17ec00f8485198e2c2c21d82610dde06d46598c23059216840178a8713d605746d98d9112de34fc6bf813313ae024455c82471b4626945148a9b0d8211242c6814508ad03c63938791130203c441784f905dd04f6271884a825329cc14082148143032c0504115928208340e98369048902763bc89348107345c4b78d910af6091412189bf0f8a00ac3e5824c804725041068d7f0046074c04189bf031e098a00fc01f12ce02743dd8962813b027400f896712d60c5c38384e910ae006c4af851d09fa029648d838c813b02744b882650a2e25ba04ec971013a0d9c04e897312de006c00f876112ce24544b8826512d60c5c383885712be0fc4225891d01021d0c1ab89770bde0f1c0f780a4813b25ac4b4801f12ce25cc48a83170e0e02744c080650a3e211455e874712ee25bc1768a77080e255204ec967022a25c200fc01f12e1008e6bf88370571007e011801f12ce0db44bb8a7912dd008e00f876b12dd008668b834d0e49007e4b789670036257c4b9891312d61c1c4b6851d047a021c0e1826507e20cc408a88b313a2009c49e801f013a24744a883570046008435c83c704e21fb431b836302ce227c45287b90ffa0562084c46902ed03be22581af05ad02e668b860a8037006c4b840a19a1a345c174872515a2176c2ee820d02f901d633982e310ca12d42c8870b0d0a1db43c6867a80e7198415a405d8eda049200fc3f10686247200dc96b00ba25cc00f801b12ce01964b6891110ae1d841bc84e9062e260433c401b92de09cc1a6805d12e625ac00f867f052e345c585843b01422e440f686ef036a258c69f8cb300360cd44eb8065198e12144b387071226001425c8ba3009a26040608db30122121c2cd85a101de215c3b084e9108a251c15e8d9105da01d45fb807313d605742d280b910ae13a44a387610e0e28a403d81b3092a21d4275843902d1) (q (ReplayFast.packedGroup 6 0x96c1ef835112d6198447440ff890a01ca07dc34d00f9035e09d8131112a048c3e440c181ae25ac33f800912de25c41a880c112cd03c63b180ac81df25bc00483510c42259c4af80c081c309dc0d040d792de00244b883510c42259c4af80c1800a25ac1628590813b28a404e8762817700340af40b58b16062c22f40ad9b561752055cda90ba902966c28d94814336cc0bd40959b66068a048cdb308e1021e0ae81be8107168c0df408182ba169203ec5a30b6d01d653f848680e729446864019803225aa035c19912cd01961298970807712444b6402b862625ca013c203041d008e23c820e803f0ac4025401992e21474002872d07021d0c2f9801912c500260048970803b191c32584c8801300144b9839312c60f7c4b5896f04b6002200dc3f711d100661ef80d4801303544b385f311d100164b8801b12ce007c4b58009003200744b7802703a2273c4af8351000a04141ec869712da0f14032827e800b36cc00e896f06a2006c4b3801f12d600140048019004e1d246c88485198e308c6598b0b08762f8417f82c90b4201f4383895f1afe062419b877b00e609dc5c880151a06262c0f68cbb00560cb4685869f0bb2008c5fc832717460d4c1aa80c103fa29ec2e489f70212032c01d406593b2097201dcda90bba082c4fe402792be009a011c96f033a067c38384610d8d00764b8896b12ce00640e8801d07b200144b9896f068601d200ec01912d6259c02689730e0e006c4af85b312260e6a00cc01f0036002400c896f12d600144b8896706a2070c383895f0a3a159443284b5071617bc34b891d0e661e1c092882f103e13ea00cc00512e6259c00d895f030202fa004c00512ce06244b88967038600743c8896b0032259c00d895f12de0d4400483d90cc21642004c96712d200743c8896b000a006400d8aab0e4e1c1c4af800912ee149451240098032007c4b5800512ce07944b48aab003a25bc00d8b0b087612e43c8835106d609842ec848519662fdc0db86ef005e166c1818cc713d605746bf829504ee002448e80bb10be36cc52085a7007634fc659883702ce1d743d284a1002a32ec0158497016a0c34035401d803a25ac002896712d225bc14a8658803b00644b7835112d625a400f80050e4e2aac4b381e504ee12e4585843b17ee06dc3838485198e006c4af8cb31afe002400e800904921c1c089855114da281c28e87130751007613086ef005e17642cd830313d6057400e8abf197600ac24b802312ee1642011c01b12ce007c4b580050032257c4b4896f06a20a540048db303ca09240268cb31a7e008c45b8a3f0e9a12b441b80a50169008e4b3896b000a25a400481e514da281c01d8712803b0d0445c859d0cc214941038aca803325cc4b5800512d20a544b3400592ce070c00d895f12ce25ac00e807312da006c4af8967003e25ac0028019003a008c0138cb3198e2c2c21d82610bb227ac3838337002a00ac24286ef036a0bcc2cd830302ba0192039c91b04fd019614489eb19760dec36c877b139e257c4b78d9105fa35fc0fe85c90ef625c46d983510212262c6d4827f13fa340c6858384804f16cc026870712260e6c4b880ff119a001c4ba4023803600644b5801d12ce25bc4b4837f12da09dc4af89690e4e1b244b8835108a61a7a00ec971003a340400f8485198e2c2c21d896712d6001413086ef036a32cc00d8019004e308c16485a1065a2f843b98575051225bc07a896d1b220d4412e896d09d2257c38384d502da008a013c0190512259c4b5801d01ea2c2c21d800504c21bbc017857512e2308c680801f090a331c6598b0b0876259c4b5800504c21bbc0da802f0b361684196896912da13a46c8896f0e0e06845f0840517d6044455c80239a2e34040158d0b1a3e32cc66389eb19760dec06481bf12da215c69f8db3042625046bf820d053a04a200ec96f003a19646bf8d17069a007c2428cc7161610ec4b3896b000a098437781b51966006c00c8c23059216845f087730aea27ac0ae85a51b221c1c4af80810a3a1d0c43585f3002a25c46d98cbb00560dec0fe8d3f038e250441b82bb0c05007600e8d17069a007c2428cc7161610ec4b3896b000a098437781b51966006c00c8c23059216845f087730aea27ac0ae85a512be25c434b851d0e0e134c46c823d081624746d98d3f04ee25bc21f8d910e5a1d0c1c985f3002a06b465d802b1afe0dec0708089128226fc4fe8d831b2a36ac1418da103be0e3c4c1401d803225bc21f8967003e25ac00d895f0e0e102c13b851d0e8625e41c585f311c223b447780d6803325bc4b3896b000a25cc00e80190e0e006c4af872d0e8612d42f984a71226066200ec96712d600644b9804d0e0e006c4af89130b660e6a00cc97312ce25ac00d8027014225c43c6879112de25cc4b3896b0e0e1474011801907b20d0c3968072803335fc0418d7f12de112c4b3896b04e61c1c00d81af157a02ac3318019003a0bac32480650a91020e07d83350229008e4b5879112e6259c002851d04e60d3400f8db312e21e346c8896f090a331c585843b04c21bbc0da8cb318460b242d08d3f009a345c383801b12be25a45fb802f025a2af454385ef0be6198c4f580d501e213740ae88b907b205a43c985a51afe04cc4f881bd1226275c0488ab9180232ec015824706f628a401188450365) (ReplayFast.packedGroup 6 0xc41a283a51026056202cc35112c60dac002851b123a012c14f80a700be258c1a8898f023e045c10d836b11722594053891d053e146c0258765122225ac39684b5000a11fc434805901ee03f444a826f025614744534059800a258c08f8117043611fc434896b0e5a12d4080851b00b200044ae85d30ada229c09c810680b3016432f405f80be21a4144847e80bf244425a80050882017c0428139087a23b447a887310e2113c0b1891112d61cb425a87650a360a2406980c30a1a0a9413482430c35017e4b58765096a1cb40ca805f12d61cb40bc851d114d017e0728911096a001407c844112d60d4405989770bde17c413482430356259c349805f00de0762059c96b0e5a12d400281010c7a229c05981670a56028c413829906521e920cac51d07d105e625a818100b5056617d89aa820f20bc3cc80c3101d0396488896b0e5a12d400283510a3616fc35485bd0512034c23f88690ada257400080591381034e144847f10d215b4295895d05321e3434640a786a225ac053829f0e66167448e8963020e001425a872d1182230c39d834701a6001c4b3896b0e5a17b446788ed0a0a2572069c51b12d61cb4144847f10d2034c18e817912cd034e3b0891104ce12d441e86470e5a039456985b901a6217c22a8299114a0ebc2ff8890820f00944b340a792d6029c0d2802512cd029e220896b06a2146c48880a7004a259a053c0050c7229f425a872d12ee178c2f788790c76263c0258761020e0a2423f886904de090c4b3805f0a4e25641d984e102b2186c05382a50329069653e89770bc6069202fc2890ec2244428d80c5105e058c2b0868d00020d6c3734059851205ac0cf8093017620bc02f8058832b059c09c850a827704ec4b740a58b9a029205bc29f1239021e2c180b6810312146638cb31a2e27ac0408087069a09420c9c7d70d29034e4b6875f069e034a09dc5e302ce1e0c256819303a904964328ad30dc209a2090cad3069228ea08ac211086500960128004822709cc3df40eb832a2e8c266813a81d309ac30740b5998e02d2047c1b7036a12e45f1808e816b32cc2d08114815b01e4139851d08fe21a4134856d0486202204dc9510cbe28fa04cc96f06861f54075878880e701cc4b587270bc61832039c967022201cc6818c2317c200144b38025174607744b581a712e224a40d48273063a113458f80b50ee62a1c1a685f31a7e12140568d171b2225bc49389231276026c66380230c0e02644b3802517462e4458f8ab5016a12e45f08c2312d6272c04186ed0ca62fdc43186ad0555026656781210efa32cc30e83f680e7308c5f0800512ce00945d181dd12d6069c49481a904e60c742268b1f016a1dcc5438b91156a12d41a685f10bde17cc69f848509721c9c0568d171b2225bc51b8915108a2a84331882f035e1bc436d88dd013612f4074867d198e008c3448083024a2b3c0d98c2317c200144b38025174607744b58971125209cc18e844d163e02d43b98a8712de17cc04d8cc70d12020c567834d0046345c0928d3f09721c9c0568d91053e27e41fb8cb30efa0e0c0108941041a044c0988073019627dc53d8bf70d561ab435380990aed06ce0328cb30efa0e0c0108941041a044c0988073019627dc53d8bf70d561ab4353856d0aee1ef404cc409013106be4b585ef0be2211455080ad146e1e520d4c96b034e17bc0918966834f28dc2c8896682130abc14f846f0d1e0b8418782f9064902b647089670221029605280ad02120242012c02512d503b625a8969039214a4432872d0302079c076417d9afe1dec0be407d8ed201f20d2c1ad12c504ce03f88b70265068e38b869705e106764b1896b0bc6164209ecd7f198e18a439289410efa29d468f893503960a2c050813d03d1066640589ca803b258c28082d5108e007204ec0cd1a3e25044fe85cd014207a40b980ab013a02b20cbc9d9035905ee174877d0e4a29d44a08d1f126a05ea0c9c8ff0de506264b8835f07f10516010814482f7083453981e102f505f62e489fd02f702840bd40918122065c0f4417b815605cc0f441458efa05120bcc96b0bc61c141d7830a82ef0cfc4b6414f8e5a174a02ec05d029d05be4b684e7106a10b20b6c4b5045a2aa449541698f220a6208ac77d090a181c06487250229058643284b512e20b444c781ad04d21db43b4876100b601f453e848b12b904760358a3f0239017e02f887706921d2c569813902cd04be194896d0ec22454350832109c204ba0afc5fd143a058a0aec96f13321e1c2f3412f8f1e04bc41741578b0e073a0a2cd171a020c1c0dd413d82e602b46c8876282772ad40414133893e05ba098cd17069a29ba066ca85019a0702094c5b504f622dc24f852e82430d3468b8383004225041068a75024104966638acf003504564a08a750229048e02682088243347c49a8112822b347c49a820d022729cc2e6809503d205fc05580ad06d21d8a088c96b0ce625e2084cda506d207d200cc6f5003104164a089fd015503be3f881a4818302d43f8408386ca10c203ec865114d006e2428080803319a40c9400980fa266c041400592ce25ac0778971018225a4004896f000a1c1c00c896b12de00244b883510036001200cc2f112be06740cf8221003103be082897101dd04164b3810512c61eec4b6410592ce00144b789710012)))) (q (q (ReplayFast.packedGroup 6 0x1b244b34029806203b42ad845b0052088a018c2890026258c4b58005000e25b43f1802112de230c460829f003e09ac13687910ec2244428d801112d21c9c33f8073006600c442f84c106021a3451d80d91172026c45a824902ce1a143d6894f02ee0d3c3f5854912fe01dc24185370b7e046404582b480630044009896312d60014003896d0b8600cc010896f0512007c135826d0f221d84488851b0ab600c41248167006a024c50d82cd10ae253a01ac09b066500ce003896d003e1e443b084e480531f444b7829f0ec22444393885f0d1a1d4c3d6809b0d0a124c051816b03aa17f407c85bf072a058c12186268043007c3c8801312c625ac002800712da1f8c2e187611222146c00889690e4e19fc0398029011a0a242ad833510ae0c8c51d84b5007a00d412480210f8a00cc3d688b90486253c0b38003014618f431d89770d0a25bc21f8109104207cc0228054806b00f45194029803e1e444b58005000e25b43f185c31222146c00889690e4e19fc03980ed051212d401a8869007a00c412480590026001c4b6851b0096007c1de83c1002225a4039896b0cfe1c9c00287e30b8612d401e89110f2200d4434828901da09ac12487c904860104240896f087e0f9c0278821005208cc1ba805711b608d40ff83b9008e012202cc7c90486010424080f912de10fc1ca4031896a25b448889690e4e19fc03981210a5600c2024c04902a5010603b82d7087e25ba01ec9690b7a0afa01ac4b512562b4c01a401f92d6004c4b18005000e25b43f185c31222146c00889690e4e19fc039891d053e0a2423f8869066a26e425a8ad3084e00f4393896d122212d4569891d053e1d8442f845b129e007c438878d15921984093403d861614ac2b684f9105e24ac01ac1930491007e25a84270e4e19dc44085f10205001e002896b0026258c18e827d001e00f44b5801f11de23b4002801112d22fdc0098b910362023c6118cb3059234fc393867f174601cc3c88265198e12142d08035163e03b42c580c1156a345c017834d150e27ac04080410eae001c32d8d911afe259c5f080890d9212e4371816703321a243be8a7b070627dc39280cb128203fc4fe8131014a139405c4041802225a400f88ef008200444b4896b0cfe05ac3858966808318040ba8967029225ac369403d8e2e02ec23f89ad0a560fb4434891d0b8600de14f801112d225ac39384b50ada13e401b84b5002225a4393867f00e625bc3c6896715461e1a01bc6630ba625ec4174035863a156a00fc01112d225ac33f897912cd004e4b585e3002225a439380050b32170c00f803512ba001c45b8757002500d64978966806325a4279857301be14da010c289011a156c19a88190d19004e31989668023004c4b7400f801e004413683908027004c002826514c5007e439896b00be21c44ae4013802614744b5401380b200144b3806f051212145d18be103ba25ac3398d3f1846331c22083510bf6258c5c880a7163e12d42c58ab50ee6008c543801f12da340c09f834d006e35fc01883ef004200c414f8967000a007c09f891312d619cc03785fb12c625b405384b50f221a5c0f183c102ea039c1ad8561006a01840098041003e0164053896d000a259c037869703c600d409f803112d60d441e0835b0f220a7c3838967147a22d44578561122612d44b586730bf6258c4e8810d117e299c08e88ed0186038c06b803d0ae5010638389d1021a299c352893b11da092c4d087c50d1e000c05e402188fe21a413783e90ada1974121882b04720b6c68b804105d6181c0418a29011218a40108941039a018c4bb859080c735fc1e283df19661df453a8131039602ac0488da51b221d8a01ec15b02ad00d602c800512ce007c09f896d014e096c34b81e300620f041ad856107de0f9c4b5867300de17ec4b1803706a205d41de8791053e244c25a8441006a28f438388bf023a1a942a085450eb500d648984b512d619cc2fd8963000a03142f8848f056a017c0a7863d006a1424449886910ca06343d089d314b100c64b38005003e04fc489896d096a25ac339806f0bf6258c2208351123a1e4434b81e302ea03cc08b835b00a2158401e8d3f003e25b46818c2317c201645d181dd014e2c7c2c58773150e25ac4b38673000a01bc2fd896306a2247412d80c9090a32cc6638b91156a1a5c0f1811706b60f2c09b8bb901061df453a8355128205040a18561027e35fc1a68023005a02240ba8913096a0a242208061002604c40e5828b00620c74036806305d60b744348305010e15c2018c0b309b213bc0188532816735fc51480ab012236946c88762807b03142f881f1091e0d6401e805f127a036c44987a1073a057445188a9132500c606f8572803f029c4b589670ce6001403785fb12c60a2422083510a3624540188697028e02cc2f481e3003e05d4079811700a21d841ad88970ac2034c1ce8aa112b20e6446d81c50c81034e4b583cb00a221bc06285f100bd02ce07a8966814f259c002807901e901be396896a80bf23b447a847c802725ac432818112ba17840b1400d800a00340098093046d016601289668063029c07c844112d60d4428d8963123a0dac14f83ef009600143b284b50e5a01640d683d912ee18f40c1819712ce11fc48a8869065609a412183a10356025c0f9818d06e61c5c14c814b0652) (q (ReplayFast.packedGroup 6 0x2743d68d7f0146026200fc013000225b400d896b12d2199c39382890d9225bc1a8845304fd006600c8005002624dc0468a2504da1e4401f8289000225b442b855b12d625bc1a8808700c610144b481e5000225b44b580050ec205bc12487af0f5a22bc45a801f118600c411283250146027c28c823a8063207c40d82cc803f00040b7810f1596206c11240198002340468b8485198e308c0028013126e32cc00d8969097200945d18bf700160b242d08607011a28943c8828912da215c69f896f1b22021c02a80bd080a061c54380c90e4a25041d1801912d600943d88015002d001e3be8a751a3e24d41d18a73016617341b480f1000d006e002808d144a09b40368697011625ba00cc0011a0212146638c23196625a425c802517462fdc00582c90b42181c05e8187150e03243928941074636444b7896b0cce25b400b8015014201a200bc0011a02121466380b305a602e2009c00112da004c010802912d6198c4b583ff0b21004e0008588801f04bc4b9400d92d600942138676800325ac00083ff001a01cc05f400d807a006c000801f12d6003400980110e0e25c40028d3f07fe070c6118485004a2e8c68b834d00f209cc58f851d001e12d42c880310b1603044bb8b9101de2ad401b829f1182185c4b78d911776019403a8cb3150e0b2400b8037053e25c44b5800107fe00142c8897712de0194139800f00360c743e5875d066601444a888e302d6286c0238662802f0124434822d0f661314049801701360ccc3b087571a061c2c05a8019019d01264b5872d0e0e001420185710b6614e43fe86cd0d35011e3b382cc806f25c44b5800107fe001403c859112ee00c439684b5063a09cc28e803d00361c1c0e18047010a1f2c3ae815102da1a3c38584c50622137401b825b029a22e41994047804a25ac002872d096a007c38383ff008e14e41fe85b30fae1a6a023c02512d6001403c872d096a147400f870707fe15cc023896b07fe1c1c27180d10335011e0358166807b006c4b8800512d600041ff81c300f601fc00184ad014201e4139851d0e5a16440b8857d095225dc327861710d208b413c84c5016202bc121815505be0374127401b800a01e400287910f1a25ac4b8831d00020ffc0e184b50e5a164428e80310e1625dc26e827302d211fc43484a90ae214ec29f801b000a14fc29d80b1003e25ac38383ff006e053446888b905961d74502401b8d3225c44bb81c3003622e41ef82cb0eca034c4b7401b81aa25ba006c0cb000325c4023800112d225ac012800500f212d402e8005038625bc00681d704b608a40c48698801b024402f843f1b2200f44b7805f1afe34fc05e8c2317c200940028079163e162c0118cc70002061c543896909722fdc37689cb159e0d3468b801b01120244202843f1b22011c4b5866704fa0c742428869045a219c4318311001a1e4412d8cb30efa02e41c18d0301be0aa43bd82dd05c201dc12182170f921c2425e8248807b35fc69f80bd18462f84012800500f22c7c2c58023198e00040c38a8712d212e45fb86ed13962b3c1a68d170036022425a804712d61214659803d017224ac681879105521ca40564047800225a413e8005001e34fc0e18c23090a0094663829f118625bc6c8835100aa0d3421f805f00f2024448e8be1017a35fc58f879104d6096c0c3858b00a632cc543802313d61df41c180fb0112011c4348865045a218c3d98d1701be003404980b90136340c3b082a90f5e0b7442a8077042d011e6118001004a25bc05e8187150e331c0e1829f06a2247412d8cb313d6121413e8055000a003c03c8b1f0b1609ac029877d07062f84011805f1afe3644506896b12d21c9c69f804712d61c9c2cb404781be36846d1877b1156100a01ec7d11afe34fc6638cb30efa02f46118be1004a2c7c2c5802313d612141c180fb011210141a6896b0cce345c06f80b9106e340c38384bc8003070c4b7835100ae1a5c05b8025000a25bc053808d096a25ac39680e104fa0124023819110d215b403b8351001e018c00080570d2e00f422082690486089c15182db00b601f2070c00512d614ac053896e81bf331c6598081028a02242e48105000d036e4b3812912c5028603d8132812b11ec4b54007800e028404a40d9822a25b206bc15f12e502fe05f8972812f025c00240c386ae030a069c28701d1032e0888972818b17b44b94007800e07a2061c29f0a0502f65f08967004a2e8c0ee400782fe001c0b940bb800e05f204ec007013902e6003813c8167001c0bd40ab8c1a25ca053c0070345029609189728143001c0504091800e0382015c0070055023e00383608117001c1184087800e0682039c18112e501be33c897280db001c3384063800e07aa030c0070d45017e003865880b3001c10f4057800e29a202ac0070629013e003810a8097099c4b94049800e1f82023c0070c61011600386208083001c4f0403d800e28ba01cc9b312e500de45f8972806b21144b94033800e00e2018c39312e500a63f3897280431f944b9401f922625ca009c93b12e5004649e8972801b14ac4b5400792e2001c0128966800f001c006801312c6096c002896b031219542e18827139a14ac1ae8293006e2472003c01312c625ac002800712da1f8c010896f003e09ac13687910a3600444b4867f00e610fc01489690e4e) (ReplayFast.packedGroup 5 0x6423f826d04d601644b48427003600741218031003a000c1448005002e004400c847f04da09ac02c8969003600944b5872d096a10240a8800112da1d54144800508fe096c0088243023625bc21f82e1083e13940b3403192ba25bc21f82e105ae01dc01d8a34804321944b5872d096a00044b68067043a1db45698a2c803f04d44b5401d8512001400180170022006423f802504da09ac02c896912d61cb425a84090f8a0804124401b804a12d402e896a803300944b5872d096a102400088690d1e09a43e580a90492149c569811b0cc6257407b8a7c802f0a2400a8d3f004a2e8c0018b1f0182162c0008d0112da308c2428cc712de0d44022808717c210140118773150e005c00c801712de0d4400a802512d6000c00283df058a096c413852b04b2053a00cccb301920064000896f051225ac4b68087080a130a00cc9eb12d21a5c05b892b0e961f2c0c785850efa29d400480cd128234fc1d18003004a00544b78351016e1d2c6c8896b0e5a0004680896d090a331c3b0801912ee05840d68d1701760f6c0034019804a25ac39684b50002049c0a7852b01b1005e4b78289010e10141a8804512d600044b6800510d211fc34b84c312d1005669f80011a0200945d18003163e162c0778c2312c613340608b8f156a01d4543802712d607444b687050bc6005412a83db000a00640098289012a21ac2958827019200b400b896b0e5a12d4000896d10ca097c3c28542802f345c3928941074632cc4b78d9117c2020c00b401992d60ffc0ce40158b6a258a008c405010e25ba005c96b0e5a25744674003800225b44b5800312c6002c0088021005200542d486d2802b0014000896d00160044146844d134e0cd418c83290006258c3328a9f12d60ffc38285e303a209543528740802300044b684e90006258c0058011000225b44b5804b153e0ffc00a80190b52013403740198a1625ac4b187050bc607444b682550d3600744288770802b25ac396800b12d6000c4b183ff0a4217ea008c96b00221cbc062401386a225ba005c00312c625ac382801b12d2199c28e812c800700140098937011a28943c880191a5600044b68d2d109e007c124885707b61d4c4698485198e308c65982f5109205940128ba30936006c5fb800b059216844b589690cce1c9c3bc8335051234fc4b7843f00aa02f40c38a870102000c4b7843f06a234ac002855b06460cd4144896b004a01c4163876f032204ec021803307de06140a9400385ae090c4cc8279053e000c00a87050ad204b2001c96f06a200044b6875312d61a1468080c9087e36440018d1719661214663877d028a29d44a083a30ec2))) (q (q (ReplayFast.packedGroup 4 0xeec1a88961121e22ac0ed400f8f2e1e743cd8005063e1e343c78791004a25ac25a896d001e004414680350616109c04b896880231e3c3c6879b0f3a1e5c007896d000a00e4270882f12de05d411589cc801f25b406b802909c21ad2003c0251b2225bc00487b7053e1e344b5878f13be29043c88d3f1746000c58f858b01de030439684b5000234044b68c23090a0014663800712de002414f878d12d61e3c4ef87910002001405b801106ae0d444718343053216444b68761153e25ac00289770bde0f1c007400792c62e3c0e884cd0bc61c142fd800b156a01d429585a9150e009c413850104aa0324659861f07b6141401683570186167400a831b087e0a245f0854300c203ac3c284050efa29d40668941000e345c0478459059e0e7a00ac96312d6178c39680aa801f00d4365800e801325ac00483ff0b2200244b585ef00020292008c00504b6209c47180b68013005469f80251746000c58f80c10b1612d4611896b0512005c00c896f1b220d440228011016e1a5c55f8be104b625a40178a870b6616b40048d1710ca13fc01084250ced00260128ba3163e0304611858b004600044b68d01019232cc66389eb0efa00242428a75019a2504003801f07b5006600c835112dd0066012896b00061cb425a801708120a2400080050022) (ReplayFast.packedGroup 3 0x2ca007c96b004a00344b185e300061cb4004878f0f1a002c6c88c23163e162c0c58007096a0a142df87ff17462e3c55a80c1099a01d454380cf03a200044b6898d07b634fc6808485153e003c05a8d170c860492006c009001a00044b6878d12d61e3c4ef801100521c2a008c0010b11003600380090f1a1e3c3c8802512d6000c25a8005051211fc4348269001a090c4b4844500da00441a58041034a06b4015819f01f2047c113836f0355004600080030012001c3c88005051211fc4348589000225b448d878f004a12d43c6800d12d21114134824312d6277c396881f018e013c331882f0fe629f44b780f701fa)) (q (ReplayFast.packedGroup 2 0x64b880251746000c58f858b01de03044b5872d096a0004680896d184612140028cc71a7e00243c8878f0f1a277c003800d12c62e3c0e884cd0bc61c142fd8285131a002c2d48ab500ea14ac2df83db01fa033c543802712d23644314802d001e0a24009855d104e097413483b101b632cc49687691a2e) (ReplayFast.packedGroup 0 0x12ce000400289710006259c13285110b11000e002811312e1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4600400a00000008000a000000004000000088000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4600400a00000008000a000000004000000088000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4600400a00000008000a000000004000000088000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 87, 91, 122, 157, 159, 175, 205, 207, 218, 229, 230, 234] 0x4600400a00000008000a000000004000000088000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j2.mp hpred)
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
    exact (j12.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)

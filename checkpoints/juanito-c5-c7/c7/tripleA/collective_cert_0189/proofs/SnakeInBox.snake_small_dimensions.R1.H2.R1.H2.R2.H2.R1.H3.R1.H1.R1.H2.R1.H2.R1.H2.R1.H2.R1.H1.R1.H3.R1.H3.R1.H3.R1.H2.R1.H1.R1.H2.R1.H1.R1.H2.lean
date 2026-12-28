import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xdc5b124a)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x2023f47c8f5)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x109e0c264)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x670ae13c24045086)) (.fork (leaf 0x13225442815) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf216424819) (leaf 0x12c828)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc6d8630a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x11fe38270)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x15a2744888d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xe6dc6250)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x11c888)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x113e2043e)) (leaf 0x1c237c50861)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x15787e))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xfc5f13e0)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x123896)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x12be50278)) (leaf 0x1fe3e47b8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 6 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 31 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 15 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 28 4 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 21 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 35 3 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x19226444885) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe05b9370)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xb4d622c2)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x10de14426)) (leaf 0x1fa3744e85d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x11e22c0780b)) (.fork (leaf 0x16e27c4b817) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf75e73cc)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xcdd94242)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x126645274)) (leaf 0x1fe3c4778eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x2023c4708c1)) (.fork (leaf 0x1a62cc4b893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xed5d3254)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc057923a)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xe21bc34831) (leaf 0x119e2c26e)) (leaf 0x1d2394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x15229444885)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x103e00260)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0xd7da834e)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x130e5a27a)) (leaf 0x2023e47b879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(prev h 1 3 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 20 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 8 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 33 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 4 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 30 2 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 11 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(inc h 36 6 (by decide))⟩,(up h 124 [123, 128, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1181fb)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xde5b524c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xb255d2b8)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x10be10266)) (leaf 0x1fa3846e8cd)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x9211404805)) (.fork (leaf 0x13225c49817) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xf55e3258)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xca58d240)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x12363f272)) (leaf 0x1f23c4748a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x2023f47c8f1)) (.fork (leaf 0x15e27c4780f) (leaf 0x1478de))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xea5cd252)) (leaf 0x1ca32462885))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xbd5732e4)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x11662526c)) (leaf 0x1c234450861)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1762744d893) (leaf 0x2b9))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xffdf825e)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xd5da4246)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x12de544a6)) (leaf 0x1fe3dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 13 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 26 2 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 32 7 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 3 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 29 2 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x2023fc5f87f)) (.fork (leaf 0x19226444809) (leaf 0x144858))) (.fork (.fork (leaf 0xe218428811) (leaf 0xe35bf24e)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xb7d68236)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x11161b268)) (leaf 0x1fe37c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1322540c815)) (.fork (leaf 0x1422644b819) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0xf95eb3d4)) (leaf 0x1ba354698c5))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xd159b244)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x12964b276)) (leaf 0x1fa3e47a8e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x43)) (.fork (leaf 0x16a2744a893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf05d93b0)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xc357f2fc)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x11de34270)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1c236450899)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xd219431825) (leaf 0x106e06262)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0xd9dac356)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x133e6027c)) (leaf 0x4007c8f61e83a06c0b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(inc h 14 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 2 2 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(prev h 20 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 34 5 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 18 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 5 4 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(inc h 31 3 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 11 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(inc h 37 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x3105209411822042804) (leaf 0x140850))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdd5b324a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb0559232)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x10ae0e264)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1aa2d44e895) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xf45e1258)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x120810)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x12163b272)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x19a2b446885) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1298a2)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xbbd702de)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x114e22442)) (leaf 0x1c237450861)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x19a32c2684b)) (.fork (leaf 0x3605009912c25044018) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xfddf425e)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0xd4da2246)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x12ce524a2)) (leaf 0x1f23dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 0 1 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 32 3 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 28 6 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 22 2 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 35 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x15226448889) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12789e)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xb6d662ca)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x10f617268)) (leaf 0x1fe3846f89f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x15e23c1780f)) (.fork (leaf 0x13225c4a889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xf85e93d0)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x122814)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x106a0b) (leaf 0x128649276)) (leaf 0x1fe3bc738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x5602c)) (.fork (leaf 0x13a2644a893) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12b826)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x11e88c)) (leaf 0x15229444829)) (.fork (.fork (leaf 0xe21b434831) (leaf 0x11be3026e)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1b23244c889)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x105603262)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xd8daa352)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x13e84c)) (leaf 0x1f23d46c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(prev h 1 7 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 27 2 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 20 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 34 3 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [82, 68, 20] (by decide))⟩,⟨⟨(up h 56 [54, 52, 24] (by decide)),(inc h 30 6 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 11 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x13222443885) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xdf5b736c)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x11a884)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x10ce12422)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x6a0940a805)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x12d82a)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x121812)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x124e42274)) (leaf 0x1de3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x2023f4788c1)) (.fork (leaf 0x1a625449883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12a8a4)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xbe57523a)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x11862926c)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce38c33863)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x63e))) (.fork (.fork (leaf 0xc21742c851) (leaf 0x101dfc260)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x124818)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x12fe5827a)) (leaf 0x1f23dc7a8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 33 3 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 4 1 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(finish h)⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 36 4 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x15a23445885) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xe55c3250)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0xe20c414811) (leaf 0xb956b2d4)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x112e1e26a)) (leaf 0x1c237c6e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1c628c31823)) (.fork (leaf 0x1b22844c895) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfadee3da)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd259d338)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x12a64d276)) (leaf 0x1fa3d4728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x73)) (.fork (leaf 0x1aa2744c895) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc216424819) (leaf 0xf15db3b4)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xc4581300)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x11ee36270)) (leaf 0x1f23c4748e7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x2023fc608bf)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x108e0a264)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xdb5af24a)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x134e6227c)) (leaf 0x1fe3f47d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 15 2 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 8, 56] (by decide)),(prev h 2 5 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(inc h 28 2 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 21 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 34 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 18 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 5 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 31 5 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(inc h 37 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x12a23444885) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdcdb224a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x119802)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x10a60d264)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x790da1ac35061092)) (.fork (leaf 0x16a2744a885) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b216424819) (leaf 0xf3de0258)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc7d8830e)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x139842)) (leaf 0x1f23c4748e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x15a27446885) (leaf 0x14685c))) (.fork (.fork (leaf 0xb215429815) (leaf 0xe7dc8250)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xbb56f238)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x114621440)) (leaf 0x1c2374688a1)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xc216428849)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x12f82e)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0xd45a1246)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x12c6514a0)) (leaf 0x1fe3e47b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 66 [68, 70, 74] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 12 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(pinD h 0 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 15 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 3 2 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(prev h 28 5 (by decide))⟩,(up h 112 [110, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 35 4 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1922a444885) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xe0dba372)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0xb5d642c6)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x10e615428)) (leaf 0x1fe3846f8d7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x12223c0880f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xf7de83ce)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xced96242)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x13b846)) (leaf 0x1fe3bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x4c018)) (.fork (leaf 0x1a62cc4d893) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xee5d5254)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc157b2f4)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0x1e21c437831) (leaf 0x11ae2e26e)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x15a29446885)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x1318b2)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0xd85a9350)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x13165b27a)) (leaf 0x1f23d4748d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(prev h 1 5 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 26 7 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 20 4 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 8 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(inc h 30 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 11 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(inc h 36 7 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x2023f47d8dd)) (.fork (leaf 0x12e23c44887) (leaf 0x13be704de))) (.fork (.fork (leaf 0xda17426845) (leaf 0xdedb636a)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0xb355f2bc)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x10c611420)) (leaf 0x1fa3846e89d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x3a05406805)) (.fork (leaf 0x16e2644b887) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf5de4258)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xcb58f240)) (leaf 0x1131ab)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x13a8c4)) (leaf 0x1f23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1a625c4a893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xeb5cf252)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x11d80a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x11762726c)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f23643c859)) (.fork (leaf 0x1762744d81b) (leaf 0x2bd))) (.fork (.fork (leaf 0x1c21842f859) (leaf 0x1308b0)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xd65a5246)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x13d8ca)) (leaf 0x1fe3dc5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 13 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 29 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 10 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x15626c4788b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xe45c124e)) (leaf 0x2023045f841))) (.fork (.fork (.fork (leaf 0xe21041882f) (leaf 0xb85692d0)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x13583a)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x13225c0c817)) (.fork (leaf 0x1b22644b819) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xfa5ed25c)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xd1d9c336)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x129e4c276)) (leaf 0x1fa3e47a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x64048)) (.fork (leaf 0x13a2644a885) (leaf 0x14b866))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf0dda3b2)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xc3d802fe)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x11e635270)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x17e2ec5b8b3)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xda19431825) (leaf 0x1328b4)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0xb214424845) (leaf 0x12589a)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x13466127c)) (leaf 0x1fe3f47d8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 56] (by decide)),(prev h 2 3 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(pinD h 28 0 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 21 2 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 34 6 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 18 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 5 5 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 31 4 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 44] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(inc h 37 6 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1141fb)) (.fork (leaf 0x3105209411021441004) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12681c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb155b2b4)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x133836)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x10a20c02803)) (.fork (leaf 0x13225c49887) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xf4de2258)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xc958b240)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x12263d272)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2023fc788c1)) (.fork (leaf 0x19a2b44e88d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xe95cb252)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xbc5712e0)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x115623444)) (leaf 0x1c236450861)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xe21b42884d)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x2b5))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xfedf625e)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xd55a3246)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x12d6534a4)) (leaf 0x1f23dc5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 7 2 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 3 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(prev h 28 7 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x1922a44c889) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe25bd24e)) (leaf 0x1171bf))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x11b886)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x110619268)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x3a06c0a813)) (.fork (leaf 0x1422644b889) (leaf 0x153876))) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0xf8dea3d2)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xd0599244)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x128e4a276)) (leaf 0x114a27))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x5d03a)) (.fork (leaf 0x16a2644a893) (leaf 0x14a864))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xefdd8256)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xc257d23c)) (leaf 0x1d22a444829)) (.fork (.fork (leaf 0x1e21c436831) (leaf 0x1388c0)) (leaf 0x1ee3bc738e3)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1ba3344e88d)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x105e04262)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0xd95ab354)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x13365f27c)) (leaf 0x2023e46c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 14 3 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(prev h 20 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 9 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 34 4 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 18 2 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 5 2 (by decide))⟩,(up h 84 [68, 116, 20] (by decide))⟩,⟨⟨(up h 56 [54, 24, 120] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1922a444887) (leaf 0x142854))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdfdb836e)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb4561234)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x10d613424)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0xb21240c809)) (.fork (leaf 0x1ae2644b817) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf6de625a)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xccd92242)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x125643274)) (leaf 0x1f63ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x2023e4788c1)) (.fork (leaf 0x1a626c4b893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xecdd2254)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xbf57723a)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xe21bc36831) (leaf 0x13783e)) (leaf 0x1ea3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23a43c869)) (leaf 0x11519b)) (.fork (.fork (leaf 0x1c21842e851) (leaf 0x102dfe260)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0xd75a7248)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x13065927a)) (leaf 0x1f23dc7a879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 20 2 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 8 2 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 33 4 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 4 3 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 56 [55, 54, 24] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩,(bitC h 12 1 4 (by decide))⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 11 2 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 36 5 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x15a2744688b) (leaf 0x1458da))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xe5dc4386)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xba56d2d8)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0x10616d) (leaf 0x11361f43c)) (leaf 0x1c237c6c861)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xe21a418829)) (.fork (leaf 0x14226444819) (leaf 0x15687c))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xfbdf025c)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd2d9e33a)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x13c848)) (leaf 0x1fa3d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x7f07e)) (.fork (leaf 0x16a2644a885) (leaf 0x14c868))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xf1ddc3b6)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc5d84306)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x11f637270)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1f23a46c8c9)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x10960b264)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xdbdb024a)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x13f84e)) (leaf 0x1fa3ec758bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 15 3 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 2 7 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(prev h 28 3 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 21 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 18 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 6 2 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 31 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdc5b1360)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x2023fc7e8fb)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x109e0c416)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1aa2d44c895) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xf35df258)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc758730c)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x11fe3846e)) (leaf 0x1d239c648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x19a2b44888d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xe75c7250)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xbad6e238)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11462126a)) (leaf 0x1c23746c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x19231c24847)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xfcdf225c)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0xd3da0246)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x12c651278)) (leaf 0x1fe3e47b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 19 2 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 31 7 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 15 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 3 1 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 28 5 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 21 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(inc h 10 2 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 35 4 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x13222442809) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe0dba24c)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb55632c4)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x10e615266)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xba1340e80d)) (.fork (leaf 0x16e25c43817) (leaf 0x151872))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf7de825a)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xce595242)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x126e46274)) (leaf 0x1fe3c4778e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x42004)) (.fork (leaf 0x1a626c49883) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xeddd4254)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xc0d7a2f2)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x11a62d26e)) (leaf 0x1ea394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19231444885)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x131832)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0xd85a9248)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x130e5a4b2)) (leaf 0x1f23dc74879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 1 4 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 26 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 8 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 33 7 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 30 3 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(prev h 36 6 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x2023f47d8f5)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xdedb624c)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb2d5e2ba)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x10c611266)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x11221404805)) (.fork (leaf 0x16e27c4c897) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xf55e33c4)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xcad8e240)) (leaf 0x3543a85d0ae1562884502a)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x13a844)) (leaf 0x1e23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x2023f47c8e1)) (.fork (leaf 0x340580a012223044010) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xeadce252)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xbdd742e6)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x116e2626c)) (leaf 0x20238450861)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b634c2d853)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2bb))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x1005f925e)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd5da4346)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x13d84a)) (leaf 0x1fe3dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 19 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 7 5 (by decide))⟩,(low h 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 29 3 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 10 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1922a444809) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xe3dc024e)) (leaf 0x1822fc50841))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xb8569236)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x111e1c268)) (leaf 0x1fe37c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x13a2540e815)) (.fork (leaf 0x13225c44819) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x12e82c)) (leaf 0x1ea3746a8d3))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xd1d9c244)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x12964b494)) (leaf 0x1fa3e47a8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xc3)) (.fork (leaf 0x16a25449885) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb215424819) (leaf 0xf0dda256)) (leaf 0x3a06c0d019231862088))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xc3d8023c)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x1e21c428831) (leaf 0x11de34466)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x202384608a1)) (leaf 0x1ba2744a88d)) (.fork (.fork (leaf 0xda19431845) (leaf 0x107607262)) (leaf 0x1b23244c859))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12581a)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x133e604be)) (leaf 0x1fe3f47d8eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 2 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [75, 68, 12] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(prev h 34 5 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 18 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 5 5 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 56 [40, 24, 120] (by decide)),(prev h 31 3 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(prev h 37 5 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x110a1f)) (.fork (leaf 0x3105209411821441004) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xb0d5a2b2)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x10ae0e41a)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1201c02803)) (.fork (leaf 0x1aa2d44a885) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xf45e13c0)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x120890)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x121e3c272)) (leaf 0x1f23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x15a2344280d) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe8dca252)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xbc571238)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x11562326a)) (leaf 0x2023846c861)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xc21742884d)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x2b3))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xfe5f525e)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xd4da2342)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x12d653278)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(conC h 7 (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 19 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 4 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 16 2 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 3 4 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 28 7 (by decide))⟩,(up h 112 [108, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 10 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1922a448889) (leaf 0x145683286))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xe1dbc24e)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x1521a418829) (leaf 0x11b806)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x10fe18268)) (leaf 0x1fe3846f85f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19e23c2780f)) (.fork (leaf 0x13225c4a819) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf8dea25a)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x122894)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x108177) (leaf 0x128649490)) (leaf 0x1fe3bc7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x5b036)) (.fork (leaf 0x13225449885) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12b8a6)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xc1d7c23c)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0xe21b428831) (leaf 0x11c63126e)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1d232454889)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x105603404)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x105145) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x13e8cc)) (leaf 0x2023e474879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 14 2 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 52, 84] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 27 3 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(prev h 34 3 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 5 1 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 56 [54, 40, 24] (by decide)),(inc h 30 7 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 24 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 2 (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 124 [128, 116, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03404805) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x15226444887) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdfdb824c)) (leaf 0x1fe3045f83f))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xb3d60234)) (leaf 0x1c22844c891)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x10d613266)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x11e21c07807)) (.fork (leaf 0x16e2644b817) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12d8aa)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x121892)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x124e42482)) (leaf 0x1f63ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x2023f4708c1)) (.fork (leaf 0x1a62cc4a893) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xec5d1254)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xbed7623a)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x118e2a26c)) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1d638c35863)) (leaf 0x3343685d09e1362484501a)) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x1025fd260)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x124898)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x12fe584ae)) (leaf 0x1f23dc7a8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 18] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(inc h 1 1 (by decide))⟩,(up h 80 [76, 72, 112] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(prev h 33 3 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 17 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 4 2 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(low h 77 [79, 73, 69, 93, 109, 13] (by decide))⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(prev h 36 4 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x19a23445885) (leaf 0x14585a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe5dc4250)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0xe210418811) (leaf 0xb9d6c2d6)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x2d83b03e06d0d41902602c) (leaf 0x11361f26a)) (leaf 0x1c237c6c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x15229c14827)) (.fork (leaf 0x1b22644a819) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfb5ef25c)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd2d9e244)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x12a64d498)) (leaf 0x1fa3d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xf3)) (.fork (leaf 0x13a2644a815) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xf1ddc256)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc4d82302)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x11ee3646a)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1a2334648c5)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x108e0a412)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xdb5af35c)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x134e624c2)) (leaf 0x1fa3ec758db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 15 3 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 8, 56] (by decide)),(prev h 2 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 54 [53, 50, 62, 38, 22, 118] (by decide)),(inc h 28 3 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 9 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 34 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 5 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 31 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 25 3 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 12 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 37 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x18a25446885) (leaf 0x13866927e))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xdcdb2362)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x119882)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x10a60d418)) (leaf 0x1fa3846e8db)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x13a25442815) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xf3de03be)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xc8589310)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x120e3a272)) (leaf 0x1e23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x19a27446885) (leaf 0x1468dc))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x129822)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xbbd70238)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x114e2226a)) (leaf 0x1c237468861)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xf21a42c849)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x158880))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x12f8ae)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xd45a1340)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x12ce52278)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 66 [70, 74, 98] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 19 3 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 2 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 3 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 28 6 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 10 3 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 35 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x15222442809) (leaf 0x143856))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12781e)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xb65652c8)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x1348b8)) (leaf 0x1fe3846f8cf)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1422644b895) (leaf 0x152874))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf85e925a)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xcf597242)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0x105177) (leaf 0x13b8c6)) (leaf 0x1fe3bc7586f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x4e01c)) (.fork (leaf 0x1a62cc49883) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xb215c24819) (leaf 0xeedd63aa)) (leaf 0x1b232462849))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x11e80c)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe21b434851) (leaf 0x11b62f26e)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x19a31446885)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x104e02262)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x18a15422805) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1fa1f43685d) (leaf 0x13165b4b4)) (leaf 0x1f23d474879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(prev h 1 6 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(pinD h 34 1 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [98, 108, 36] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(inc h 30 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 24 2 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 2, 98] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [54, 46, 126] (by decide)),(prev h 36 7 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x14e25c47887) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdf5b724c)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x11a804)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x10ce12266)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x9a11406805)) (.fork (leaf 0x1ae2644b887) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xf5de43c6)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xcbd90240)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x124641274)) (leaf 0x1f63bc758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023f4788e1)) (.fork (leaf 0x1a626c4a893) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x12a824)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x11d88a)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x117e2826c)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ca38c32863)) (.fork (leaf 0x17626c4981b) (leaf 0x2bf))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x1015fb260)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0xd65a5348)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x12f65727a)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 19 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 7 7 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 33 2 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 36 3 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1962ac4788b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x128820)) (leaf 0x20230450841))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xb8d6a2d2)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1358ba)) (leaf 0x1c237c6e8d9)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1422644a889) (leaf 0x15587a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfadee25c)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd259d244)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x129e4c496)) (leaf 0x1fa3e47a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x6604c)) (.fork (leaf 0x16a2744c895) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xf15db256)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xc458123c)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x11e635468)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1fe3dc5f8b7)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x108609264)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xdadae24a)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1fe1fc3b85f) (leaf 0x1346614c0)) (leaf 0x1fe3f47d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(prev h 2 4 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 9 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(prev h 34 6 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 5 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 31 4 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 25 2 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 2 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 63 [59, 47, 127] (by decide)),(prev h 37 6 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1161fb)) (.fork (leaf 0x3105208c11021441004) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xb1d5c2b6)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1338b6)) (leaf 0x1fa3846e8d5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x3205404805)) (.fork (leaf 0x16e2644b893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xf4de23c2)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xc9d8c240)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x122e3e272)) (leaf 0x1d2394648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x2023fc708c1)) (.fork (leaf 0x15a2744680d) (leaf 0x14785e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xe9dcc252)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xbcd722e2)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x13683c)) (leaf 0x20238468861)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1aa34c2a853)) (.fork (leaf 0x17627c4e89b) (leaf 0x2b7))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xff5f725e)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd55a3344)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x12de54278)) (leaf 0x1fe3dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 19 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 32 6 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 3 5 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 10 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x15226444809) (leaf 0x146685286))) (.fork (.fork (leaf 0xe218428849) (leaf 0xe2dbe24e)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xb7567236)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x110e1a268)) (leaf 0x1fe37c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1a624c29813)) (.fork (leaf 0x1b22844c897) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xf95eb25a)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xd0d9a244)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x128e4a492)) (leaf 0x400788ee1d83a0680b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x60040)) (.fork (leaf 0x13a25449885) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf05d9256)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xc2d7e23c)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x11d633270)) (leaf 0x1de39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1422744c895)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x106605262)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0xd9dac248)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x13365f4bc)) (leaf 0x1f23a46c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 14 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 2 1 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(prev h 34 4 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 18 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 5 3 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(inc h 31 2 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(prev h 37 4 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x2023f46e87d)) (.fork (leaf 0x15226444885) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe05b924c)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xb45612c0)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x10de14266)) (leaf 0x1fa3746685d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1322240c809)) (.fork (leaf 0x16e25c49817) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf75e725a)) (leaf 0x1e234464851))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcd593242)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x125e44274)) (leaf 0x1d638c658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x2023e4708c1)) (.fork (leaf 0x1a625c49883) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xecdd23a2)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xbfd7823a)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x1378be)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3ec3e87b)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x1035ff260)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0xd7da8248)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x1306594b0)) (leaf 0x2023e47b8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(prev h 1 2 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 33 5 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 17 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 4 4 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(prev h 36 5 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x19a2b44688b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xe65c5250)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x11c808)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x113e2026a)) (leaf 0x1c237c68861)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1b226444819) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xfc5f125c)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x123816)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x13c8c8)) (leaf 0x1fe3e47b8e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1aa2644a885) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xf25dd3b8)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc6585308)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x11f63746c)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x2023f4708dd)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x10960b414)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xdbdb035e)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x13f8ce)) (leaf 0x1fa3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 15 4 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 28 4 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 21 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(prev h 18 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 6 3 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 31 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(cycle h [110, 112, 126, 128] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x121c432808310c53956045807d10c612044324e53939e279c4f48d671391390e7218e3d1341390e7218ce11321390e71f8e43130138fe7288e3f12dd39464b389691c9f393c433844f10d1393e0288863089621a2726ce451c9a2952722ca471c3e2922726ce4d146e2912726ce171c9a28d270bca271c2e28a2726ce4d1c8e392c5118a25141a283c72289b313a633745028e4993e622dc4fa4cdd99ba27aa722ca0f141a26a445989aa9c97391c72589b89c8f391c71e89a29c8f391c67089929c8f390c72389829c9b38fc7264e439c7e390c4b84e3f9c7e384c4ae4e3f9c7e384471d8947129224fc4a08931123a245c44989189c9b39347218e471c9638f46708a0b19ba27ac50489f513e625c44c18993134626e44e989b3136a26a44d589a1132226044b7896712d20344271886699bb392c71f8e131c86391c6708e3d1ace337472089b7128e27444ae89ed12e227344c189b31326268a725ce4b1c7a2692725ce4b19c22652725ce471c962612723ce431c8e25d2721ce431c26257a721ce3f1c86253271fce111c7e24ca708c92b1c2224b2720c9db1c822762726ce4d1c7a33847258e471c26390c4f789f113b2276c6b389d119ba26dc4d28995130a25d44af894b1c8324fc44f894099bb276c4ec89a9116226aa6b3c9db13b226fc45a89c09c9b39347238e4b1c7a33847098e3f13aa275c4df89c11ace257c4ba8985132a26944db89b9135226ac4d18993130625c44ae8cdd1266251c49f8941015612a44324cdd925633744964d679c8638fc4a5894d128224cc6b3892c9c9b393471e8ce11c96391c7098e431c7e38ec4dd89bd135226944ca898512e625d44b3895f1296253449f89350032245c48e4e479c26391c4b04e1392aa384c4ab4e4d9c7a39344d34e3d933238744cd4e4d99c239344cb4ce1931238544c54e4d9c9639344c34e4b9c96391c4bb897912ce25844aa8ce112ad39367268e4b12f539367268e3d12c939367268e4112a539367268e45127939367268e491251393666b8cd51229392e71e8e4712c538f67208e3d12a139067228e41127539167248e45124d392666a8cd31225391e71e8e43129d38f67208e3d127139067228e41124939166698cd11221390e71e8e3f126d38f67208e3d124539066688ccf121d38fe71e8e3b124138f66678ccd121938ee6668ccb121538e66528879194538b67168b909c6f38b45c74e359c5a2e32719ce2d171538c67168b889c5f2e1c716c871170938ae00488db001538a600488d90015389e00488d70015389600288d3000d388e00288d1000d388600288cf000d387e00488b90015387600288af000d386e00088ab0005386600088a90005385e00088a70005385600088a50005384e00088a100053846000889b0005383e43d88731111383643c8871110d382e439887b1109382643888791105381e3cf800a9c0b1e740054e038f36002a700c799001537fe3cb800a9bfb1ddc0054dfb8eea002a6fcc773001537de3b8800a9beb1dbc0054df38eda002a6f8c76b001537be3b4800a9bdb1d9c0054deb8ec6002a6f4c7610015379e3af800a9bcb1d740054de380161d6c0044de180161d640044ddf80161d5c0044ddd80161d540044ddb8e0a001a6ecc703000d375e38080069bab1bfc0034dd38dfa001a6e8c6fb000d373e37c80069b9b1bdc0034dcb8d96001a6e4c6c9000d371e36380069b8b1b140034dc38d86001a6e0c6c1000d36fe35f80069b7b1aec0034dbb8d72001a6dcc6b7000d36de35a80069b6b1acc0034db38d62001a6d8c6af000d36be35680069b5b001c35580049b57001c35480049b53001c35380049b4f001c35280049b4b001c35180049b47001c35080049b431a440014d9f8d1e000a6cec68d0005366e34580029b331a240014d978d0e000a6cac5a70005364e296800a9b2314ac0054d8f8a52002a6c6c5270015362e292800a9b13148c0054d878a42002a6c2c5070005360e23380069b0311940034d7f88c6001a6bec461000d35ee22f80069af311740034d7788b6001a6bac459000d35ce22b80069ae311540034d6f800611440004d6d886e000a6b5c435000535a620b80029acf10540014d65865600226b1c3290011358619380089abf0c940044d5d864600226adc3210011356618f80089aaf0c0c0044d55860200226a9c2ff0011354617e80089a9f0bec0044d4d85ee00226a5c2f50011352617980089a8f0bc40044d4580120bbc0054d4380120bb40054d41852a001269fc293000934f614880049a770a3c0024d39851a001269bc28b000934d614480049a670a1c0024d3184ba0012697c25b000934b612c80049a57095c0024d2984aa0012693c2530009349612880049a47093c0024d21849a001268fc2490009347612380049a3709140024d198486001268bc24100093456002823f000d344e002823d000d3446002823b000d343e0028239000d34360028237000d342e0028235000d342611180009a0f04cc0004d0581e20022681c0ef00113406076800899ff03ac0044cfd81d2000267dc0e7000133e6072800099ef01a40024cf580ce0012679c065000933c6031800499df01840024ced80be0012675c05d000933a602d800499cf015c0004ce580aa0002671c00100a6000a670c0470001337e022800099bb00ac0004cdb8052) (ReplayFast.packedGroup 6 0xffa79dc71110453c9e38587191c153b263d987170d7937166e584991b8a21ac0d68f15907621f26dfc5811c1d3c1e37886f510ea3cbe11782e09e37012c024887e9e1f33a47758d1f05c13c7e0d481a303563c7c787878d1e3535566aa8e0c9e3721f443587c310821ed43f888d51e3615047978f071b7e3c544328ec91e2e15ba764c8650a8202bc764856e9daf111c33e4f1b838e21f442087b510d61f0c3f88f1b0e9a191278dc5411e35375637086d31c153c6e43e886b0f8621043da87f11e5e3c6a6dfc87d0fea20ec6e6882e9e373c6c46a887d108236fc173822f1ba936fe71388cb10ee1d94324822f10e93c6e46a887d10820b8c1708f1b1bab21d437086d31c161fd4397883a9e37389c18e87650cce389c3b28f1b10ee195c32c8863006e07e278dc2ad0552208a787c13710fa21ac3e188410f6a1e343f888d50a823c3c2b78f071e3621942168f1510ea1fd441d872f045e0b8a78dc5410ade3c5c25f8ec9015d3c5e01a842710c53b2603f806f010a218c2128875045e109c77580b09e0f1b3c7834eeb85c60b846968d331c113c3e3da886b0b5a3c3c2f54f2f90d616b479785ea9e3f06ac0d181a910fa210443587c3034a3c7c7758ec911ba1e5478b88750fe63c6c41e4ec990fa21ac3e18ec910821ed43f88dd51c1e21f4420886b0f861fcc41e87a10f4e20ec6df88d50f6a1cf478c88750dc21bc443281c71dae20bc1588dcd05c2382c11585ad10ee17ac38e849f10ce01e405a4dd590fa21043da886b0f861fc42aa85ed0b5a37543d187ab1e3221d479386e11e753c9e43e87f5107637344174f19862a3c62783c87d10821b747834dd590d621f43e185550bda16b42f388410f6a1fc446a8837107a37547938f150dba1b8443288751e7a15c402180af1e4602c2775c3171dd621f479687f51e6e383c4358f390b5a394c79d4f3d90fa20dc15f822f05c53cee43e88410f6a21ac3e18e0b1e761fc46f68df11e4e20da79dc87d10d6370c6df85e71bee20da729ceeb10fa3cdc707886b0f86394c2aa85e69ca721ac43e8f2d0fea3bac79b8e0f1e7216bc2d68e290ff21fdc42087b50f86176472987810fe1394e43e886b0f86235478a86dd0dc2219443a803f016202bc6748e53014602740ab815b025a0f1474283ab002e045c08a8d05032e34dc69e82e69e7321f443587c30aaa17b279bc87d10d61f0c7644f2d9dd621f4420886b0f8620ec41e8f2d10ee3ccc7648e0e9e6b0b9c46582e29e671e8c3d583171e630dec46683769e5b21043da886b0f863cb44174f2f9ae2174a796c7b510d6373438b8f271bee383c2d58d870bd6174c795cdc51e5335c47054eeb90fa21043da886b0f861fcc41d883d0f4238043d3831706f60ddc46688771dd60f9c434882f1b9a1c5c38e88671e4e157c2cd8e4f0892035c04388629e4f21ac2f685e70b5a3c966e28e0a9e3f04dc43e884110d61f0c7648f1f1e2e383c2aa8f209e4733a47294f2190d214dc2bb4f1f90fa1fcc41e8e0110d214dc2d04f1d8e46382a78dc7a10f4e3c6611783769e2f3b243c08e0e9e2b21ac37286d71c1616b424785ea9e273b24788c5551c1d3c3e6b885d29e1b01e44334f0b893e17aa784c87d105a1cdc41d4f079c161c8c782c7f510753c0e3c0878d1c1d3c060d181bb1cf93bfe2c1858d1c1d3bf64378137038d3bee20888629df31f343e2886b074621f277bc07902b93bd618b83191de710b42b74ef1855e0aa44338eef889a21da776c5470a66383a775c7b510553ba643280311dcf01fc0574ee587060e244154ee38a7614bc7074ee1885a3b7e2b8856f1b0e14ec7074edd85560b9276dc51d0a2e2194433804f00ee035a76cc3cd100e21f276bc87d0fe6211c4154ed590da1ffc26c86089da71bb437586e7015e00fc43a4ed1880221f2767c26d04c23822766c47d09813b2e1ff887c9d9321ac2a685ab0bd93b1e31c886e9d8b080443a4ec390de04dc0e64ec19992336266eccdd180d3afe66e8c049d7b33746014ebb99ba300270cce1915a53ae670c8ad09d6f38645674eb59c322b32759ce1915953ac670c8ac89c9b39345334e459c8a294a757ce4514a13ab67228a4e9d5739145264ea99c8a292a70bce1714653a9e70b8a309d4b385c5174ea39c2e28b2750ce171455392e7258a209d3f392c50f4e479c8e280a74ece471401390e72189ca9d37390c4e44e579cae26ba74cce57135938f671e899e9d2f38f44ce4ce199c2263a74acce1131938fe71f897e9ca339444b64e939ca225aa709ce1312b53a4670989589c2338444984e8f9c2224ba71dce3b123d3a3671d891c9d17332c4844e8990f62022743c87b0b813a1643c83a49d0721c40f44e8190c6007c44580209cff0d6c1f882e89cfb19044374e7b883e10bc73cc02710c539de1c9886a9ceb06044354e7388ee1302738c1a3030139be72a8087098210844314e6d839621ba735c2e11a420b92734c865013e01e413480b49ccf153c2ac8e0e9ccb21d40eb822703f1398e0eb81f89cc31c544114e5f8f6a1edc0b14e5d8fee209a72dc345069a383272cc07902c533765fe8e1b17fd38665628e19158d392e7238a071c963372729c0a1014621ac70484a51c42382a723ce431c8e394a725ce471c96274a721ce571c8626c2723ce431c8e26d272bc9a91356395672a886708f6)) (q (ReplayFast.packedGroup 6 0x8c41128ef919f221b42c4886899f333e443380c5204a3b0c4344ef990ce21dc71083810112092c7e181e71c9e1a0a761c58910da380470282c3058234b46959047208a21f447b886b03763b0c77c8ee5010e04f40b14ef98a6e38148138ef51dca0f0a761c8f710d60c5c76190011df20ef285bce07046608ac1178875216a219c157906b2156412c17388771c0238144348589217221b434180c10c96193443190b7204a40bc1618d2d1a5621f4823904511ee21ac0dd813d1fb942e64338e4f08923f0c03b8862a16f0a940408f62a16b381c115823310ee21a4226871d2091426e4378137213542ce7128e0aa163372470550af8b5e053443550ab84da0b64130822f10ea08ac1198e072156219c434858910da409483550ad995a0e5465750ab845621dc855844d10d142ae11588770466381c38e9048a0d7219c43b80db01ba393c44a906aa153330c66250a787260f02852c0c301963b3a851c71d104d42860ce886ca13f33d4704509d898a2192843c86500f2421a82ac863082613146bd9054a137071c437509987060eea83fd07f10f9425e4df849b13814256047824aa12729a42ab8a6aa123154c440508f90ee1a0447d867ea11b0a6c1538e08a1170b0c831508984f2421e01f8fbca10b102443150839caa01e4043886510c6125420c84c4a10306a40d181ab10fa21ac83fc7c320e941f643e8ffb20e941ee0fd88911d8941e67098e50a0ef09f41df5075907a21f2839c27705c141c620f8408a0df2e4c32d8b94a0db2e945d381ed03e221fa835c68320d3192c4315067827a059a832c867204a382403980dca0c7097c171506185ca0b84135902ea09b4134824505f9a4e3f72827c22f209e0b8282ec86d204a38240a38196a0b701cc046902ea0b3219c7e180db011a409282bc48f20ab1264705505387b23822825ce050ea61d248258826a0a3013c0438fc2a09f097c1359024a08f20fc43e504b90d2381c3a487512096412415490471db6218c29c8598a08f38043a98e050e8221a42c4886d10de411c0e5504ba09621a2826c87711ce1a12825ce4f0b123bc4436904b10ce3f0c826851d00f22192826c7410ea63804702886f208e072a825c51710de1d043a98e011c0a21a42c4886d208e072c43750498d0221da823c1a90356411641c887ca0873f0c820c08710c540fe433807301860372809c4c310c9405e80b9012a07b144c433503b8a7210942b7503987120e0c414503790ee086c44b8220a06b184c30b886d027a21aa819c3391dde1662818c08f00ea40be15e82c11c1140b62f6886aa0570744320502980de058a813c42d0f2a15ba77ac3151dea21d2812c0c1018e3822811c86b0c2217b2810c86d033233d40ce501f821a041c706501d87260ef280dc13d02c9406633a86791101405e0dd861510d940560da81bf10de404e30c886aa0232194049806d016d403e43781ad0391403636a86e31c15402e37986f1077940260e3886ea00f21644115005852e0af41745003819a3d6c70450018212042c43f4fff8c2618fa7fec8630826238c2054ffb87361f544354ff990ce013c06c4ff7842e21da7fac1131c193fce28188669fe3219421686f109813fbe13a8e089fdb027c0498e09070209d41df4feb8ff20f6c43e4fe99fce224473c4fe790c633ac67980209fcb03844334fe38996219273dc86319d633cc73c8e7b006a21927f0c51710cd3f7e43280b1111e02d27eec17f10d53f6e29b88689fb321ac6768ce902fd3f5e4348fd58a6e16627e9c19b10d93f4643b81e1042d3f3e7278f949f9b107c2b74fcb90ee089c7e4c1d7042d3f1e43e81ad07263b2a7e2c6db0d9a382a7e1c0d710cd3f0603d806b1c113efe43585a90c4617b27dec0af10c93eee78b80ae9f7306b40d181af10fa21b43fb883c9f6f21f43fb8613108e20f27dac1f910e93ece433850111da140a7d8c86910ce3ea444084fd1ad6166a7d7c7a30f42383a7d6c17d10d53eae3d387ab1c1d3c462a68f109f5310f422088809f4f21a422685989f4b21bc43086389f47145c0e54fa18c9610227cfc1a903953e7611483749e4304dc7904f9b90d621b42d48f131f3316243054ef99df21f0c30d8f8e9f2f06d40d48f690b5221b27cac59910d13e4e07a80ff1ed53c4e4358f130bd93e4643485890b353e3e0bd886a9f1b218c44b802310c53e2e38e88229f033e046154f7f9efe31e27c4cf8118593e1e7c08c2e9f0b3dfc63d4f8389a613fa7c0cc271c4630a27bfcc751c5231da7bec869066a38342cd8e291b7f16246df4f7190d606b47b84f7b835a21ac0d681a9036a21b42d485ea9ca7394c61f4f799ca631027bbce5318853dd662782c718a13dce649835319293dc61c9817a9edf1ed43db815c9edb389c17c4f6b868e0cfc7064f698c1221b27b3c4710912382a7b2c18310d53d8e710838104953d862cc88689ebf0e0c0ae4f5d83fe21d26afc87d07f6357c1a38e0c9eb71354067886c9eb321bc28986389eaf0df445e83789eab08ac1724f5390de145c42f86389ea307f443a4f4f8b3221a27a6c27304ce38227a5c6110c813d2613782631c113d1e437884b0c2e19027a2c557022221aa7a1c5130c713d06383870f1c153cfe09e81669ca730ec7128c3c9e73107c79bc5310af13cb628e86389e4706b40e84f3d838e21ba6afc3fb1abe) (ReplayFast.packedGroup 6 0x488641a887ca43f1404433521d8042218a90dc5e710d54866305886ca42f179443552158bde21aa909c5ed10d548462f4886aa41f13f44334e859ff63a12906c67f10ed482e3368874a4130ff443e5207880621f2902c68310ed480e3428876a40319c443a51ff9c4e1d928fec0b510c9385670a8058a3f7072443751f9839e21ba8fbc1cd10dd47d60e3886ea3e7072c43751f18b4621a28f7c4ff10cd47b627d8866a3d7103c43151e981b6219a8f3c0b110c947960598864a3c702dc43251e1898221928efc4c910c9477606e8866a3b7086c43b51d99c42092a8ebc21f10ed475606c8866a3a7131c43251d1804a218a8e7c01f10c5473670a8452a39719bc43a51c98cd621d28e3c66910e9467e700919ea38b050c2dd886aa38721b46c68d8f0c15470615483e8a37f08ac1ba51bd8082108c43251bb90ca025403780b4a37319f443b51b790ca01fc8dac033015d46ce34e87ae9db33fac76c886ca363214c3da8822a1e321dc10c8217045a43c28d7c78f0f06383a808c8651e2e10948088862a35b024c04f8e08a357388435e51a990ea0a04731c2290066398a8d3c1a3035a21b43fb887ca34b21f41c98ed106c20f028d1c1a3035a21b472e887ca3430e4c1df519f9bee448a8cecf110aed3fee1ca8ffaa3371edc4298e60a333215c73051978552465611582e0a327393c22482169c2338444a2519195aa2b5a8c7cad515b1463656a8adaa3172c9c5955189964e2cb28c3cb27165146165a78b52a3072d3c5aa5181969e2d4286fd0df16c545fe86f8b64a2fb437c5b050dda1ba308286dd0db1891436686c8c70a1af435c64050d5a1aa32228bdcad515b945e656a8adea2ef2c9c5975175964e2cc28b9cb27166545c65a78b56a2df2d3c5ac516d969e2d6a8b5d0df16cd45a686f8b68a2cf43746115165a1ba30928b1d0db1895458686d8c4ca2bf4364639515da1ae320a8add0d51915456656a8ae0a2af437c5b550d1a1a232ea722ce4514c9433e8678caaa15b42b46584e4d9c9a29fa8aac58f0b0a383a8a9c0f301f638328a8c22b05d5453e4328d311a4a02d279bc03300863cdc431514d86aa0d5c706514b8ca21d928a4c03f008219a28a3d025033545160468162a287219472c807902da02d28a0c865084a10cc431913f80ee3ef289ec5711b0e15ba89dc6f304fe2192889c7910add447e88f911310ce219443483dd07c201e47e190f51c9e43a2889d11307c21bac37a8f2ea27321a4874859d1b124462821c8671c9e1124821512d9caa44b289bc70d20ad44d620f8862a26710a420d8880a26321942b885dd099544be3e1887ca25b1734082815ca24f37dc7074fa3810a3822738ce7110d5447e117911ea253068c0e6511fa2260f8488f86eb0dea0b8288fc86922262194142911f10c611141f082e110a61c5446f91291f4639548934fa38d9e1b7427d84fd0e763e8c881886d079644ae0d181ab10fa21ac3e1883aa24f237c1f082e10e2a14e4429912710c944a629c885310ca01e4893c0af1da6109c890882ea24b15bc2bc87812247363470751218fca15ba88fc865050a00cc03f8fbca23b3c442bc511b89a63da288cce011c1d445e43e83cb10d944563688f40a2270f741418315077544466bc8d7d1ed1443e43585b9091e17aa886c8690a721114874510b80f202ba884cf5f1a06058a883ce4f21d144160398e08a20713442698e0aa20316a42e950ff881a218a87ece4f088a11347e58862a1f706bc313886aa1f30c741dd50f790d6383c78885bd0bd943d629e853702b943ce43b829f206e43c6101820b10fd43be69a8d4101bd43b66998d3d01bd43ae1e483fea1d3166443450e790d216042d050e58a2e071a871c8650a2a438626090131d3f11e482b4e4b90ca130426586d70dca35e4705503f90ce40fc06e8e8d8196382271dc13d029221ac3e18e519e2217b2709c15d02ca01bc81a8e17a05e21f2720ce4113c539367268e459c8a385c51b8a429c8339046b38e9b13c939067208e11128a384c7288e3f19c238f472b8d67138938467088e3b1d16241c4828e8d122e223448c4e179c2e392c74e89f513e63a7c50688b7141d437e86f886d21c221bc5af81ab16b9437e86f887d16be18945ae50e196be405c5ae50df96be40545ae50dd983a388460f50dba1b6219c62382b31889436e6238721188943666368e2718dd435e63f831918f943566428e2b190d434665b8cb921a2434e400886ca1a332e47f58cb6a19f329c1c48ca8a15b32b465790ad1ff73fec43e50cd827a058a865c7952075432615782b3104d431e7068f6b06120dda862c46b1c15430e7b58ed0a183219c06d80d7115a0b841728e6b1a3634f4704506b972619345ca50b7883a220285ac5370add42ae68a8d131a1e4192825d04b1c0a42ac85a8867216e209c159906b05cd42fe29b8ef4a17b17ac43550bba0ae2192761cfd510d141ae4338e05104e0acc4158389045621dc38b822f10ea08cc7008e0720d63b0c72780d10d0621a43268589049621b481282c3058234ac82387dd077d3b0e7038233045608bc43a88671c0a209c1598fc310d233e4043886299f321dc32584490d053be67048d2b078942de1178875045621dc1198e07216e218c3258683089221a285bd0b710ca381c119822b045e21d485a8867055e41ac855904b05ce))) (q (q (ReplayFast.packedGroup 6 0x8bc43a4fa188423e82946c4491f2949de3989276a51734c47b252898a6e21a2943c2e707d60f0a942c1e31ed94a0e06090251d9e4a061738d2b078549fe1358e08a4fb0b9c46282e4a4f707747b652798b12383a93bc72f1c1549d669d8e08a4e7346c7045271891a382a935cbb717664924935526fa05e0b9a936c7bf0fe149ae5e58bc717c22f748c69269a2f63044607924d1d2e318472b4db59b6a382a88bc6110c2e445a933c3c707a221f4309886ca4cb08ac8605263845e41ca6e7cd531c1948168dc92051b5e373c70552619ff60efa92fc03710c546f601c91bd10c5497603880891c1138fe1cc83bea2bb40bc76782e6a2b721dc388869b23713aae432842d2025435e5e08bda9f0b2f045eb4e2f97322ea274ace95175d38ce5cc8baea2fb45f47194f899f1238ba8c3d17d1c5d462657c9188a1b7436c8c3516195f2461a8c8d19115d1458e5428a9e9eef2a14552516b94ba29ba754ca5d14e93a867508ea8a2b3456474ace9522d63e267c48f7721b7436c8b191611eff3dfc7c290d71d56456c8ae514b8f0e452a783c6eb1e0d456e720915aa25344a44374e119c2238fa74dce111d35390e7088e42a4a3384492851599c22456274ace111d2945ae708916a9f1338447c44f779c223dda86dce1121b5458e7089162a2c338448b04f7f9c223dfa7c2ce111f09435e70890d69d573844755515d9c2245728adce1122b541e67089078a19f38448674e419c22390292dc62f1021496639a84dca4af1eb42ca52559016170a929c3a9074d391e1d481ea9c87390c72352519c8627f274dce9b24a141e683c89f8a19f433c4fc4e3f9c7e27e2928ce3f13fd390671f8e40a1a3434465f50ad993642b2927cc9921593a6664d8e9899c3326474c515fa2be324272bce57192145968b28ce09d633ac4670524da2ca3162925ceb118b133765f38cdca31f2f9c8c7524997ca463a923cbbb179d3a2e5dc8bcea2db2eec5e84e2d9c5a2e8a8c0d181174545ce8b9916ca2d345cc8b44f879f0e45a2748caf316113a4e5798b0a9c332abc70c50d595623862726ce4d152d3a9e7268a949d3b3a747534e479c8e435283cd07913bd38fe71f89dea19f38fc8674e3d99823312747c9191d1d38e648c8e38a1b343646475167a2ce38f2670d16718b53a5e8b38c54a1bb43746294e3da1ba315a71fce3f1389390e71f8e42a0f338fc83c50d1996a4342856cca121593a6664f90aca2bf319c8af4e5798ca457a8b2cc1522c93ac6609916499bb2fec66e518f97f2337275fcbf71d7d46365fa8ebe9d7b2fcc75e517b97e23af275dcbef1d7545e65f68ebaa2b345645d54e959d2a2e6a8acce95172d38b65c18e2ca3032e047164e3796fe38da86fcb7d1c6d38d65bd8e34a2ff2de471a4e3396ee38ca718cb751c6545ae8b58e309c5f2dc47184e959d2a38ba8b5ce9516e545b65a6916ca2d32d2c8b6516f969245ba8abcb4722dd45c65a291709f032d0c8b851839682460a8c2cb3f23053e267c49184a2fb2cec8c24e959d2a45f27c4ce95167945ce59291729f0f2c8c8b95175964245d2729cb1f22e945de58e91769ef32c6c8bb5189963246228c5cb1723113dde7bb918aa30f2c4c8c54e959d2a461a7bbcb151d2b3a5457b50db95f63a5674a8ae6a2c73a545754e199586386275ccac11d713ace55f8eb89d6f2af475b4eb595763ad28b0d1611d65464655b8eb29d2b3a548c8516195723a5674a8a9c9eff2a8474ace9515053e165438e959d2a29b286bca711d2b3a5452d4eab9d2a297a757ca411d5d3ab651f8eaca2bb45747554ea994763aaa74ace951d51457674a8a3c9d4f287475350d594363a9a752ca191d493a8e50b8ea4a2b7456c7514ea194263a8a74ace951d41456e50a8e959d2a27da720ce9513f5390e7218e409d373a6c7204e959d2a2772867c9e11d2b3a544e150799d2a271a708ce1120f13b066638ec09d1f24147474e39920e3a3a856d0ad1c72433a8afd15f22b5436686c90d4a2bf457c8ae50d9a1b2435a8afd15f1f09436686c8f7ea2bf31ac8af50d998d243628b2d16522c1459e8b39162a1bb437486d5165a2ca3dda8b3d1671ef1437686e8e52a2cb459461c5167a2ce30da86ed0dd186945968b28f86a2cf459c7c450dda1ba3e028b2cc1b22c9459e60c9166a1bb305c86e4e2f96de38ba8b6d16d22ad45be8b79168a2e345c48b55183a30645fa8c2d18521bd45f68be8b392301461e58891869c3338648ac4eb99d7245e275bceb722f53ad675a918c9d673acc8c75191a3222ad47584ea994723aa2750ca111d4138fe71f8e569d2b3a5474c4e3f9c7e38f274ace951d2d38fe71f8ce09d2b3a544be8e9312863a42747ce8f1d16246a869cfeb21a5491613d913ba27621d282ad05510c940ae81591f69efb0cbc7be4f37807e3cda8a5c549229539be03c8e6ea3830ce48e05011885a404285cc44d217142567109094a087113482152438a6e21a2895c1a92255450621691409fff3ffc4374f4b9e9621ba796cf2d10dd3b267108ec8a1db43b443350efa1de219a7c6cf8d1cf14906715832ca47f067c436523d87f621f291dc60d10d948e631f886ea46f168443452358b3e21a2919c59b10d148c62ce8868a45f190c437522d8c7a21ba915c63b10dd48a6302886ca44f181c4365225843a21da911c83710f9) (ReplayFast.packedGroup 6 0x8ac9c853a9a75221a44118389275a2194979932b0add4eb618c879507754eae605823318114ea6432934710ce21d4140910d236e218a787cf0f23cd46a643a831523513eae7d58e5a9f731c747dc8876a74f1f0c3d887f0a74b2e9c4618ba4a7472e4c0f28b94a7432194037816719e247f2979c8651e2e10949798fbca73f21bc9cec1ad23e54e6e0d191f2a73327d426a89f2a5fb4614551918b25fa2bf29cbc20f040a21fa9cac3190f220eea9c9c20924813ee61139390a387313c62882cd059638229bac15d077633949ba5127a24e470c7dc8dfb1c1d4e469a1871505c14e3e4df80a113813b7e5ea88c917a54d1e9a38ede9b273ff46c99232a71b03e40ae534590ee11249a2538b8f4241f29c4cb930ca62e529c3c65123fd3a0e43b88630cb63a0a9c2cbd517a6084c103887ea6af219401f93569be737cc8225291a52221b26f9cdf31e294e0e1cc8fdca7031df43c48e0e9ccf29ac7338a689f772e9c0f78ba49dbf219443780791dbe21a429b90e926fe208c41387bb23e621948d3935b10d64de478888750af20a047dd537f9c9e4d0c9b8537da5de21b29bdc5cf10454de68ce8f1126ef23ac2bc4edf9dbe47ca9bac3190add34265d68bc299f70e1c9734edf90ca01e476f8cfb071209f4684526fa04a4daa9b3c869265243a47d38fe526ce410a684c15d19ca21947de83bb1e2e0c642b74ce58a7a21a267dd1f510ca208c13e93431a0e219403c91fd1f7a33ec6728cdb1a1221dc415926f10fa1fdc436886926e614f429c816710c6062402780e2a4df4d0c03c886926e614f429c932b02ce218c1c38cf1009e3f0c730926ea6e74ca4874937189f23f0a684d3430e3a1c448ee8fc305ce0b8466f8d0910fd4dbe7e188b701c54db67f28fc319ea3cda9b5cfe511464772883d1071f854da624f8e0aa6cf34dc84f53658af215bc3c48f10a6c738249b0c14702c54d769ae8864a6bf0a0443a4edf90ca01e476f87b70fce21a4995856f1e2e09f47de535d884a3c5c43a935785023ef276fcedf23e53cde14f82b71c113b7e432807910de20ac8d3886b10d24d6c76f827d1f793b7e4328f171dbe1e343ca8f031e223cdc43a4edf9dbe4d5a9adc7fd0fe64c129acc1a910f94d5e4328ee70aee0ee49955355a34e06bc9845127a386449a76fc5551dbd4d4e34b9340a6a32f541088bd2a69f46b48fe534d9caa483a9a5c9bf093e270268ecd1d20494d266778d371c114d1e43781371e794d1643b869526194d0e390871f10ce4d061558876a0530504814533f8fee1fcc71d886c9e173c2c435533d9cce38ac7fa52699c662f245f1918d1c5e2f145ef9268a67721bc09b91f6a6734ca402793378a8a218a99ace231c154cce07e80f9263e43a28a5ce2722953e7618d8f9ca663219401f8f4d1f793856116803d1c294cbe3fb882aa65b313c3958c50a65714e497990f49ab7356c8eb53299c9e43a2993d1a710554c960518e08a6470cc4706532190ce395403f91ed263f1114431531d9e3a3c5298dc22b10ed4c6678887c924254c5e6c190bca62b1e5443a50fba1f621f2989cbd5041a2f4a988c653238d3c966958fdc9dcf219497f857110c63c5c773524d97662f1c5f1918d1822493472b8c611d2e303c8bd8bdd17be2f545e98bc3041a2eb47048ba703e62e926ebcdd71e494c3e6278c51057e0b0c7045089a1122192986c64b23714c2e0a1813d24514c260a1813d1ed14c1e24288629e1716fc785530590fa06a4436530386920d04706530190ca47f444e91e2a5ff15dc4708570a5fb3ad457652fba43635f490952f990fa1c9c3d29046a5ef2e4c0ec8b94a5eb1e5494752f19aee4bc2979c07f10c542462a89090a5e335c485e52ef90ce40948ee52ed84664ab2975c1d51ed94ba609b81d0a5cf074c8ec507ba0f621d2962c07925894b96433844525c711d48f64d239ea2348c7da52e190ea1114226886310ee4b7e01b8e64a5bb21f480a923ca5b7405443e52d99536455454c52d790ea08a47da52d590d60f4c09e901b02ce0e2c1c6901f1eca39d46748d311c114b4e64a8e5b19254b465ea8bd3258219dc44052cf94d6043c5344f1d8e4a3c72966d1d3259702a40528e089feb3d147fa4fab9c3e3eaa95ac22f25694b268f6912d21d149e691b90e724f14736221869923994b1e21f8eff24694b1672a8087226a4782961c9f5019227ca960cbd50cf62f4a6abcfdd1aae3d927e4cfc910ed4afe29c853d10c6021c0af52bd8a6a15247d74f259af23c9295dd0431f294ae66c7921aa55f1f0c85e52898a26219c9448383255e21a429c853d10c6021c0ae52b79e2215c295ac23304564ab443b52b3a0ae1f2c85e52b190d2162491852a58c964a92957c51d0a26219c1579289255e08ac43b886920861662957c867055e0e0c954807323ba33d40b152ad90ea108432591c6a557410c87452a985c20b9469d8ecea54f1dfc3c58e0ea4ff49f41178d3b05c239ac93f52a59caa021c84252a39c464312950cd931c1d431623f90c49df3023477c528184c24a0294fc64923fd4a76182830d1c194a563c98ef2a51314742898867055e4a2494a8863010e3f0c72790e8a537313c93b8c50a53332547d58c92a52f46bc779529590d2219c157929310ee08ac8608e4f21d14a4e22485989f433e8443152919c1e16c42c09218a51f)) (q (ReplayFast.packedGroup 6 0x4dc91b8d910782537c7fd902c9adb21dc21f85a51ada423aa6fc1a303a1537672790e8a7cf219c29c8863010e41049f38389070e4cbca3e886d1cd64bbaa6ac8630a7243a2a6dd4d310ce536c846947d29aa01cc1c48ce502c633d47f28e4f21d1536e43382e105ca4304136905b205e393c8ee8cf502ce339487454d999ea4772a6ad08d28fa01cca6a54d7854e51f481287bd299e415aa6ac38902b952e623f94b8a96b52d47f254d384c2534616082e2a99f21b42d48ed4a99b0fe41bb54cb84c20e441de54c9a1a62092a63c86b0bb2174aa62c2ab2181530e81782e2a98305048178d5ea97f36348d754bd9de2410aa5dc4d3201952e682b9012a96f0aac7e154b5854e4092a59c3890706208aa58d1c502c152be72a8ce50b9a0572a54c6110c2652a2859c49d21664b2aa0fc13721f6506c9bb85dd283e21aaa45c61110d9529e87d81370ae215bc2ee949b10d6529c81a948b02824f046909274a95b395423b8162a9574e3443154a990fa468443554a790d6351409f8e751e8a407c2b854a58c22184c43594a3872621f2a50c44d10d1527e7af815d07121c74411549d866e0c341ba549b9caa3394a4cc5cd02cd525e435813f02ce33fc73a549586ee0dd419b8f6aa9271914a48d0fb03a1523e79391eea91b34146aa548ba06a21f47b592dca9130ce48df4eaf80fe02e270cc69f0d3a0b828acc7f71e294e264288faf0f624cba934c2bd05cd36ce6468db324d149ae6468db324d549366d98c8d2499459e6d99166a847508c9c491589eff4e24a118f7e9d4f3a9c70c50d59d4e4352708d3891c213a6e9c48e9aa0f34e2483c50cfa712433a720d3891c813aa6a118ea89c87390c7575251a7124942758cdb31d613a56a1193891d2945966d99164a2bf32348af516ba84645aa72bcc8d1cad436664690d8a49736cc9254e979b663a5a86ecdb321b9436ea11938921b53e269c494231f11521ea118a60a90b508c5314e459c8a29f2a41cf1f23e5520601d856ea8ff43ec788912710d551f615982af104551ee82d887c9af335e4a3ccdd31c1551de1c48ffb0fba41daa3ac283227551ce8e2813d206a21ac3e19471a0ae42f2a37c54b0202218aa36d01510fa185c309886b1e0221b2a35c315077551a60b991fca8cf219c881921ea8cb01e48ee4e9d84563a72a31c5870afa2202a30c04f05763f0aa2fce4f08924f847e1545da38a3da2a2dc3c907d151661e482a107d1515e43e87c324454c4643a8425262135566b18d54a8ab0e0c0b25453890a14fc2e9544f90ca11d4a27545190da489c47a9228a89f107c8f0544d889a21a2a25d34510c5512682b8e0b0f963deaa23c3c71c1949ee1c5830f24f53b36432841f1d99511632391aaa88745e475d8f85a10a3e12a20cd011c193a7618b83749c931c34726c7ff104d47160a491c510d93a9e7228ea71502393453488bb14d5390e9c48e43141e28347248e9ca10b2fa476f8bea9b6730c49228c329c8b3914a11ca5719ca29629c4c941271221d4219893ea71325049c48865008624fa9c4c941085e24fa726ca7b1c993a769288e9ca5ef4bdc9c48874a5d74bac1c294229b6f36dc6d99084a6e3393c9b8541da83a218aa1fc281077950f621691e0a873107ca1c543b9e0e1fc2a1cc5390add50de13e93faa86b032c26b8e091c463d02a19c6130c8950c646383c0a82f0504a0b542fa80621d2a16c16326de4c22a15c9bf25962702975c8771dea508c9bb857910ea107c97588629b9f08a4a0e4d619ac2373aa0ed41d10ed50a60b78141078a099470450418a72410487a54279726077c5ca542582063db2a11c8771dea4ddc2bc8875085e107c114886306fa013c0eb922528163d446b080f71b9d508643a842f083e4b5c0eb8862a28f451c436541fa67a39d2a0cc153283150760278fc899bf3f0c66f91dca83733947ed8166a8330e140aa815121a63cfc0b3886d0fee4f02a0bc0931fb941fe87d83ef20fd4f764368dbf1ec24f7491354158c2219129afd35f0775504e7de91e31a4e33c470450c3a18621f2a08d1632321503e043815ca81b21dc7048f370412476aa05c42d10ea107c4318087281310bc20f940790c650160eb91ce9aeb47ac6ba9084a807089c15582e0a80310b443a53ffa48a4fea9fec2af1e0d4fee1559194a7f30fcc1de53f78dde1ba41dd93f5862a21d26c0d2271b024862975c10325d54fce82b909ca7e347142d48166a7db4fb443653ef90ca453c13483bca7db36fc90c53eb879e38329f4d1531aa239d29cac79326be4e529f3d24319ca3d7a9f2c1430b92058a9f1c53910c54f8615d8876a1f7405487d53df9e2216dc90953dd9c9e4dba9edc1d910e94f6615082b923594f5e18c856ea7ab0e5c73a53d381ee4f4609f8160a79f21a491b92310a7a393c8e7534790de4d1c09b91f4a1f30a0487c53cd888a151487453c390fa0e147b593c2a79705149e353c990fa0e4c76891a5070a4f047b593c781ee059a9bbd3770aed4f161c383c4a7873b441d6837ca78321f41c9813f21854efe7688361077935ce8f68d7323dd4ef63d8933f1cbd4eee0ef8fb4a77305140b253b78b523c4a9dac30b27670e3c1de53b18fba484a9d3c78d274d4ebe7fd83bca68f219413e93469f5732547d58c92a75302447045127a34e068c8935347a68e219c9d4871d10ee) (ReplayFast.packedGroup 6 0x43a2ab1c8770892423aaadd55b10aa20ac42a8dd11045556e28987b72ab5558676793faaab741044334e479e2215c29d5d4e92756303ca7e53e790ce0aac828526d90aa49b43fa93e710ee553e3848826a7cf49b49f3886d0a26147443382ab2156389476793faa4db4f9c436851310ce49b43d9851d28e6553c3da88670f6e1ecca398163010e218c7278e46a54b021c431844925493a761988e9c9c8f219c2248877055608ac86052b990d61f0c95c92aeaaab393c919526d90aa20ac3f9851d0a26219ca3e93e710da419493688772aaa391c9538d892875555642a851310ce51f482190e8a4db49b4433885528fa08acaaa526d90aa20ac3f9886728fa1bc4936905110c5391e3f986f110aa1fc43df87c310663b844358e7d026e537a936c5350a9249b4aa653e790aa1fdc9f3882aa4db4a9c93653e7a0ca1474289850b0a324f9a6c0cdf31e2a36fc3e08d80a7cf215443387f72192184c73e87b10f6e1bc43ca842d208215ec91b8dbf1bfa4f9c93191c8a0cb21d413b90649d1b030c74652279b7e489c91d87fd0b6e383aaaad4dd21813d1e75f94fd181e34ee8bd8ebd210a2f62aabd47d211a1edc3da80732aad4afe4338073257d419643a851d0a26219c83288771a763d1c1c487b10f6a08bc171905b2aaa0572741d05b1edd51c643595510bfa51c26a4cd4906763a0c723833caaab1474289886710aa339491b822f05c2432486982a705c60b0415e95552ab636fc8aa905caab71e04aad83151e2221ac1c983c4aabf03e407e929310c54afe95f8866aabb05040b0555baab6218c2a59292aab703e40828576a57f051c0608fe51c9e4afaaacd05b205e555e0a38162aaab381482590c905c1361e6c38d8d246d554e11782e2aaa31c247264f4790ce2154a3e822f05c150ee82192309a7721d41178d3b0a3a0b8a69dd06510ee144c69d885510ce51f443e90432876021c431853921d150ee4338855104654d442a882b0fe651f477187810f7e50ea95fd2bf21d134ee43e851310ce21541c487b51a7651b43198613206a4afc7a390c9208643a27a3c51321a63f4c42a88670f6a0e2472f914501a63d1a69dc86710fa1ecc69d87f50fee21b4a398e5f2a9e021c2248862aa9f1ed41c48e5f02ca021c431854b21d134ee42a886710fa1ed43d887b30712432441390430e1234ec8228df3227134ee433927728f202348ee8163238a51cc7b484d710d9419643a851d0a26500c4335479858651e2957d2af10d551e615f92771c3a38226c0d2271b0251e2792c86d0fee4862828d05110cd3d1e4338e7d1e8e51b4309903510da3c9483290251a763f4a792cd2d1e49553670787f31055552e42e8638aa93144c23a91e0a5bf4b7c43a5475a8ea0eeaaa3c8670a264b92aa2c27d07753b5e43b864b1dad38669a98e18aa8733bc70454d9845e09e41704df99bea37e483a546b850251aa6e5d2131b964852899d1331f31479e38a88269e9b21948d68f4d23cd3b4e76986eb10c9527e0ae83871ebe059c79d949f29b24572aa0c847265d54fe727804f21d21524431553d90ce3f0c7f282b9204954ee4328f1723cd54e67158e0c9a4b0eec69283c0aa6f10b4891d12326ed54d6433937f21d154ce7fd81752421363ea7085791b1e3c0a879c099013e024c04b88771e6e43cc0278fd12359545e43e8393028204fca8b8e091a42357aa32d46510cd54c638a8866a2cb08a418a837ca49349245f0918d18222f748bd8c0f22ca2f648bc8c0d22ce457ca97cc631eea4372a96c38704da0a8c84ac1e1212954ae4fa89f32732400c43654119c1a0c141c783c0a30746148c18b3722c2544ca084f5b93ea3d6c4f95151852e0af48a8552998be549e86c8c96aa4b218c74780131c71548e4df80951381521e1ea92089d5b3ab4a4353b3860a4ecaa90c30d070a50929fcd3f906f9547e69a8d331f8d5316a628866a84b078ca12551d99ca14e47b681e310c5546e8858864aa330c341c283c0aa2f04fc43e8393278234ec6af5311a38e4c44a8ac1e510c550fe18a943eaa272a6c2c58a98a9fb30448b28e9729f935566aa8ba6aa233f7c431550f883e10b4a86d1a910c5542e2168875062a09dca1054d188f2382a7a4c3f905c5540ea8295031e925342a84cdfb1dc5541e7878fbca7d30b8c1fc91fa9aab19945d24d6381e603ec6b18d5527d14bde435833f25ed541614b82bd05c9540e7048f4905460b82a80c0f9281d4bde7b5901f027e39d29d1d3a325ee218aa7fc0751c1153f66308e56a63b21f43fb931ca27f00c489f4d71a3c235c4809533b835a4ceaa7dca9b153253e62c5813110d953de435921511ee4842a7ac84521f6469c0d18dc510da39748888f40a34b21f40d691a4a7074b2c9c154f3860a0e5c1e051199be6446482254f180e6023493a4f9990ca404c477909ca52343ec8d381a325223e6443654ef9fb65382a76c31707753a666308e9918be4362a75c5510aa6406478854e9993a3dcc67054e78f1e1eec8ff54e5974e19845d24d999b324882a71d0910af1448e2b792370f1e1e0c7029122a97f209c411935b0f7651faa70c1370add35b609b81d0a167124485953e790ce08cc21693e729ba4304157934305564324a3e8e5d10ee1fcc1c4886d0d2635b4a70909110d6537c09b9237297e15baa70cef5085a15ec2bc8795235e)))) (q (q (q (ReplayFast.packedGroup 6 0x567eacf95a4ab530e4443e55a5ab4a56a407c81692b560eec77a8ee8ab5709f413088650a26219c95590e9211a393cad555a9ab5221d49eb827d04c221942898ef310ce1e0c4348f4f24f2393c82194b510d956ae67a8fe4a7af0eec97993d6ab5309dc8db8ef507755696ad2887504ee46dc77a83baab4b569421692f32b4f09f443255a590de47cc87d8fa725564ca443382a71fca426c43493770ade448c6f8831927da349481255a18b9e5682ad1d35d0add56869498862ab3f567c9498862ab3f021c7d38866ab3b0b8c695908cab37423482c503fa5de40fcabc886c99d33bcc43a559990ca3c5ca9d959919d23ef2a7fc08f29fd52f643494bd21d156664328f172a763ef46988fa2ab2f2194ac38d26ab2b453c13483beab271f2478955919c0e423aac7c86b094a42f28a4cdff1e2941a68349148ab1b3c4c87d91f2ab1734fc8ed545f888a517aac4c13723e94aae9558868a813502443a4d27a3c6349caa1531580664c54ac3c0312b0b3c5c2b750ad90ca1b5c24c91d2a88f48f4904839f288d36066c0886ca6e74d0c9b94ef980e63be286cd0d9215939167228a92a90b39145484e439c865212ac1c54b020a218a95dd2bb10d1449e87d9126a5ab0f4496a5435818650d2a2fd45f10cd4fde37593f6a4f349e443452c7a58e21a2832d06510f9555eaab88669f3f3e7c437554baa9621baaa4d54910c94f961c493e4a8c351844335421885a508293dc33524f5385609c8e14a5e710b4979532180f24c8267dc27119f54d7620f935ca79b4f344345581888a21a2946d28d10d14a4e94988689b8b43ec6e254e78a82539aa90c3372a414cee99d886ea6d74dac433557f8caa47faabec3991c1155ee3c887c30fe155e63fb8f6899cb2f0c5e28ce5177d55de3098d7aaaeb09f48d055739086209a9dbd3b710d555c63da8389077d41960dc9064aadf482445f9206aadb0eb49035559863a09dc1dd54e78c92539a9d5cbb1175a2f1c5e18be3275541ae9d1906b10ed555e289847723d9559e67a8eceaad70e241ee90d310553db6433851523d9507e437851d10de184491c4ee1a48a0b54770884511fe1d4c42d874f04ee09f41d78389283e3db41c188249edb21ac437887d21a63b2c9ad81a910da1ffc7b691f49b77219443a842d1d5646bc8f090571b76471a7b6c86510ea04dc434842d1d56478482b95371b763b8c3c191c6a83f4e7c43e54a79ff6481a85bc575085642da9bec86f0a3a3b1a770c27d10ca3b84437851d1d8d51be28e91e09dc33b84a37887d035a06a4435886d070609f4432827710ea0e249228ee510461ffc3a4870f20ae3aaaa37c38907063cec43b827d10ca09dc43a82611a32491416d946f20a24df443193271dca208c72a842110d61fd43a4870f20ae477aa37c38307123982770c27710ea0ebc13e8d19248a3b84a37838510ca47cc0e8851d085a404c8f086451caa40d4a53878f283d51be1c483af05aa3b2c1ee90d310553b8613e8f2d10c935ee43e90151d95496e437861724714df6730932f26f93a0e43b87112689527e13b8874a5bb3cec43b54db826e3b1a794cae3238a2b92937d26f10cd349e7de8d2723c5372e6e58f292429556e3848822a0cb0e4c768526da4da21f4832851d0a26556ca6d92dca8e3192c6ba4f5781f603cc7b590c706623d5a7c6c42108623e3296ed02710ce215473e81371e4640ac0d4886d25ba21dc932c2ab24c94b76435886725ba557cab48f6f104620ac91b87171b7e1f24a385569810e55a2672cbbd274a38ba9d5cbdf1d7e34ec9d554db8a3a49b443e851310ce2154a6d822b10ee339429c85372082218c1c483b9010e51f4934949ea9b7215443e853729b5556eaad926d10fa419428e851310ce142c741925b0f6e1ecc3da87e71af63bb495f886d0c2221ac0a08ce502c93bb6a69908d05c20b9415e8ece9af71bc42898867046608ac117887725da35ec431810502b942c61a8887e9af7395403c808710c61084472864b213a3bec8e58d7b216155864359057242150ee86482cf21a63b2a9f3d20b11f6472292dc85510562154433947d24b617dc9f3886311ca48c292dc85510ce51f443690ab24b64f9c43188e524614f9e9f3943b10ed496e869885528fa21f480a86f11b12365470292a71d121fc492d8ffb0c5a3b2c31482bd20b61f24ab08eed1dc221dca37949e9d073a0c7b655638bee48da741c7b50f6e3a0c4338163010e01cc4318421254a558c43b4e8390fa40544338e8310da3db4ab58877055655948f480c72acd55ae3da87b710ce21f442a956b21920a9caab90d32ab20e44765556ba08643a27b6c86710aa51f49328877208643a2932d56524c94b763c587b123fe1924328887727ce218a741c86710aa3a0c1c48153104620ac2fb937f0b493a0e308886b0282409c43e90150de2219c42a956310ee557c7419263062e0e4c1e2826d2a2e40bc1728ecb25ba08cc1ad90d31eda20ac32687e7085a471a741c87d219251f484690d31d060e84765556990c61084952556390fa219cab0886705560af47aa555ba4da4194289851d10aa556cab1954f2ad1559e43382ab10da42acab3556990ce21dc155887d1eaa219c82d8877055655947e15563a04e389442a88671ba21ffc6ec886d10461edc3da92bf2ace558ca808862aacf558443355659c9e) (ReplayFast.packedGroup 6 0x57e443b91a9275a4bcc2b74f158e9e1d1c78a83890706208a78ac7510e9e47cc9958f1510d6505443694e304fa56941e283912a8a57fc3a392372652580443b90bb221a571c4318827104646a47028feaac0343a43a39601089a4aac8d88867257e423278ac27d29c60e4cad283c49fd704dc1c495f125e615bc6f58f110ae1538e39f94e30e9e3fac78a874728ee20ba7f5c87d0fee3faa9dec47702b93fae4368feb277a0e0caff9601238221dab02c0f71c1958061c194bd21ea21a29dec86d277a1d3c39f94e32bfe1d443a3882304fa0e24af894770c8a47cc9cd934707124dec4359601297e04ac1dd537bab064dec0ae54bf8ade15dc25994bf217a47140b153bd8e9e538c8fa87510c89580e8e08876a9c71d3c3a394e307120e0c41154e390fa43ecaff94e32c061d3c3a393bd2c0a560c13e882f1cbe56941dd5605ab063b64a5e91c110ed4ef643e90fb2bfe538cb01958304fa1d3c3a388231cbe56941dd5603a06a47caa71c7470e9e57fc43e90fb29c60e241c18822a9c7538c8f9515990fa18848ac560190fa5804b0193bcac0321f43e1912b2c023c52b01d0fb2c03185c8f955ff8ea21d1c9908868abfb3fec18c87e30781356e6ad8ff6a5cf09cc15b92e69f6748c48748deb1b7d560eac18868abbb219c8f695dd1f65574e29f84732ba557ee78b843110c957e69958fa6abef56ac3224f0d9c9e11147868fc2abeb01fc9c655f3975a45ec5e48bdcabe30c643f383baabdf219c03b8fc2abdb184c322539ba73621baaf5c85b104544fe89f8864a5fb21b459a951325f957a643387132b6d572eae58864a89306b4a24886aab2721ac6f09592a80f42cc8e94fc984523f2292fce4f088a497ca03512f834606a4897886aabcf38046ff9218abcb3c9ca2255e390d63d9445f8faca99b4b6ca6655e1835a48baaefc3c72185577638c9102a943528443b55db9cf2224490e55d987e20df2aebd1dd2a860b9aaeac22f04f20abc17055439a7a34b4aa155d38b66174a800c86b200239d47d681b7014e21faae8c2c105cd573e0dd901510d6189c43e52cd90d63f748d692ccab9b14dc98a55cb80623ef2ae4d343055e208aa9fce4f2a7e36fc91855c7ab8e3bc487455c7a0660f2c1c183e8ab8b560c29b8166ab8721a47788f4ea8db0714a368e7ca5b70714763922f11f24b6aae0c6d30db21b5c8438874a8df2194375946ea6d302846e4936910d556fe42d8711104d56f69f38874a1630d3c85855bb8c0648c2adcc8690a724a4aa25c031007e512aadbc44d23d9512ea258874ab6b144c32255b39ed6430c6959208a4a745148824e8584ee09f443a842d10c933f61fa8cfd1d0a070492981c2a92b52547b588cd06f54f5e0a28168a4eb34ac93a5111a222382a90ac70d28cd35b6432905723a53ea624a84931f5136ce7278db29f2b21a42268f949a37184443554e3a06a05a2ad8c85b1d8d33a68598fdc9b671c8406a91eca1b73bc415791ec9acb48fc6b28fd29d4f4e8c7538e431d363a8c7568a791c8a2aac7598af11d263e1c8c08a8d154e3adc5778b071ca6455c86f8ba114e62a245518eb515da2c0c7bc8f8122fe2e7c5db916d1c823a848b5916323222bfc8c591851c622e745d98bcd231e54ac70490db2626461c9358db329472efc9d28bbc9a2f345c436519fa0ae21ac859901f1ec949967fa8f64a9eb415ca7a886aab3f1c1c3fa8826ab5756ac433959f10ee1ed42e785c907121eecab2926510de47d46fb8137233e528c18c8ef5062a219443a8079084a4dac7e1959710c5528e43383c1077634947fd90bb10da528c6748f68a33f55942b78579063237c46929279233d49962e7959f10ee56ac1c485c90f6a499443395650a3a23cc287851f10ca01e49b58fc3053e0aec15b93431a4e209c78b8869246e56c418b8d25005e0f041dd94e31c2a42ec79b95a11ff6346c73e886d017602fc43e8d6d026e3c8c90a81b127ae35a443f8e1b28c556c689195afa8d621d2932d26510cd56b6433807904ea4bba7cdc86d1bc21ff49f654e390ce01e41e083bb1a4a529413a926f10d9467e85d886c99d3346c9b591e900e63cda68dc8670186032c79b8e091a363f0aac6c51d10c942ee43390591e6e0adc039926eab571ed4ad585cf0b920e243de87bb2176144c288850910de47cc7cf8df70346426cac68ffb077e0f0413b831919d15636435887d10de21a490990bd2b1a12b482b935b246e467c2c694e30e5a4882abad49f077542ee43295a52a8956ae3da85cf071256ac437851310ca5694aa24df78c66408e87d91f2ab570e243da85cf0f7656ac434886d204637ec6fb90bb23e6144c3198fb710ca55d47cd50bb8b92173c1c487b521d2137c27788690f7a43ec88d8f692b4a20648d3954510d642ec90a5023871217243da85cf0f7656ac87484df204615dcad68ffb2b4a0f02ad6d3d71ad9408e4368def1be237b49eb91f30a26408c7db957510c94f5e43690fb1f7e469c7b455aba4f221b290ac7bb21f642f490a8dfb27da204ca5f511b90da1ffc88d4f9b8f7621b42e4838920ee51dca518f9a9e271ea4a3154a38ffa1fdca518f12ab4b0c6418b8ef5062a15bc432887504fa4bcaad0d0251c1221b40618d178fee184c7b455979a6e2194ac395971a2e3ef2acfc3890b92173c3da87bb2b3e568271fc2611c7d)) (q (ReplayFast.packedGroup 6 0x3d2413e8eab10e93e4643e8dc70352074273dc8472b9237ea6e3c5d11b8d4f9e13b8875248a3a1493c87830af637f49f35229a47648a48698d7aac1f3f947e180c7054e583a6e3c48308da371c434886f1cf6215423b847d1caa3e44a1d8e78aa4f26fc24e89c09cf33a9c7058e23217e218c7e19343211a209467987fd2aea3fa473c88750862403429b90e72a4d55d6412958301f20564a9b95749f2311dc72a943b1fc9555669e8d411af5549e43a94e72a4d3d2678c8277045e3d22aa8d0c3071e38327ffce312c7d3e4e3fe91aeaa4f46bca938e0e9d0323049034dc788ee371c236848310de39ec423885b08fa3954434943b10da3f9406380c11d9e02f406288631f863bb49fd9343211a08cc1178231044a0b444128e23072221d48698e0b1f2e481c6ec81bd240621fc32685371d023e4ca9b4e7bab9237ea6e3cdc70f76172c437887d108e120c2368e551cf63ffc3fb95511cba184c25c84b70a3a4324705937f2aaa498c7c88e0f10ea1f3c6fc8fb71bda4f9a73dc5cb1dea0e243da886d08ee39541dd826104da4094a1d8fe49b8f21bc43e884728fa37ee23b8e5528763f0aab9c0bd1fc9584e8b19190abb7576c4314e9190d61fd497e4ea78ffe1c244124fd590d6415c3eb90bcaa4f197c9f350d9a1b23dcca93533588ee395499a82af1f86393c7ea533588ee395499a8fc31c9e3f5299ac5cd266a393c7ea5335a66a3a9c748887d2c264d0c42881a910da06b443585a921f611f44318477090611b472a8fe52ae63b549ad8e0b1b96415c7118f7b211a3fec6e08dfb1b8e33cc93c8e7b01f23fa47f38e7910ea19648de86970f0e19ca73dd3651d0a39ec0ac83beac273a9c99a8e9110fa06a443681ad10d616a487d8477090611b472a95511c16372c82b8e231ef637ecb098fc31c9e3f52b09c86d08ee39549a182a728fa586c2e587bb1c1e584c6c68fe51d1a48ea748ce5510863a444368e5d26fe3f52748cea7266a11dc72a81a31d223f0c7278fd49d2321ac42190fb090611b4a3e90c90b8e4c1497ece0b20ae4bf2753d33510de405c42c8e7c99cb19248e34fd59faa21a297ec7d321793ca679492fca0d741ac6724ead946e3ab2a5fd4bf146e3ca47535249a97e49228c1cf29230549aea5f926aa49b52fc92654239e5228dc83594229eff28dc7bf4ea1946e3a82716d06b1c5938be8358e2e9d6352fc7584e959e5228dc74a4e33a0d638ca925d4bf24953e267948a371f1146068359180a3233ca48c850d5a1aa3ca47484e939e52435474956419e522bb2b1fd06b173958f6a5f8c0c9c8b39145554e439c8629e2b1dce45155958e67948aeeac6f3ca45785635a0d62e7ab19d06b174158c6a5f8c0ea0f752fc60855a19c8629da99ad33510b247ca99ad3351c9e3f5a99ac4771caa4cd41578fc2a66b4cd423b8e552b424d0c7e15623978e2eb45f196229ec709c47b14d09a9ca3422ad0d0d3104d50c6a1883be9f2f21f41538f972119535e00895da9fd3218c6798fe89ec7076c7b1554ba4da552aa1dce4f1d854cd623b8e55266a0abc7e18e4f1fad4cd68f98e55266a4d0c9b88fd6a66b216423b848308da395441388230712172c2e387b51f9e3f0c7f2829b054e4cd4b05887d287621b47fd83930722529443594d72179582e43e80c12c153e5e8178f96a87750ec1df53358fea4cd4ad054b5a96a3f0a697cd2f20f53e8e0378fa2abe7152429a8e0ea9fb52fc5db8bb3179a2f848c68cdd29fa49ac60794a32be558be1c98e74ac5b407c945562b827a01e40b35253a4a6058ab14d0172455589e09e8e58ac4b4e3c432528ba51639d2b11cbc31e8f52fc7a3562184ee49148e45443a1ae510a7a3cbdf1e8d41be436814720dd509e43492790ffa3b8a837c86d01823f4aa42c867089a483a830d063211a4182831c2c120c54e8e7278449217621daa15d097285621aa728ce5110d5518e6df866328c551de31a9476a1ab391455990d49c8b390c7228a77274621aca4292cf15014e8e7218e45212629da835d06b10ea4e8c83788769f1f42cc7c74e43946e390a837d06f284e218ab0fc2af01c553a6a7490d0ac3b1c7498d9390aaf321b43109578aaab11dc72a8fc32c27584caaa561b8ffa209a9f9cda31b524fcab0cc233045621dc2269048ac2f15442bc56159d1e005471c56138b0221a2b08c38f10f9583e06090251d9e0e441e1529f8ae64a7c78853a5976e2f2c5e68bbd274a2ec29f9c865201a4fcaaf2d00d2bca382aa94ce9721ba3184a94560da0ae3e62b05c0c7205e38247cbc3911d9555ce87d82af2ae621f47cb81a901863b5499a908ca60b1ffc3fa9304ac131e4c29b8ef2ac0f123c80653bd9caa4ef295fc51d0dd239ba882c08d220946c62109548aa2b194ca8a52aba05e481a7f5c32f066a38326a1c4450a9243a2adbc8670e3a56da6a2cd451a8638f486892d319c1571e8748d89246152fe6058233181149ce7ec9272a8ef43ec8fd55f9a3ea074487d86449e2b3fec3e183bcabdf393c22684491de257bc43151d983c24762a84c56f2a1215c2affc56f2b0614fc0ae8f5f0712208aa71c8690e9e1d44a7181d123ea43ec32254e384fa538caff874f0e8e04dc78a90fb038a06b4b00932b265257e44338fc3055e5724af89477297e4d1aafcd10d2bf2218ab00c3890706208aafcc27d2656) (ReplayFast.packedGroup 6 0x5ac2675cceb1fd155beab7887cabe30e24af852e780f64b9ab69d58910dd49ee081927aada3184473e4fbb90ea2efc7dd9622ad9f423497756cd8c2239f2b65cafd151254a2b5fc7f52d7d5b26b5a91e10dbe42cab63c6131cf935fe6bf8504ad8b313ca3c8c50ad870d0c70656c1883e15e2b5fc70910595af62899238aaf71bacabd542b90ca5ad48f086df20ad5aa6b54942aa74b2f2c9d28bbead770c6418b856ea707344480b8617206a4e0c4355457a1663d928a4c87d0f864524a2b56b9853e21da782c87d091e415c78e8f04ad6f47140b88e50a31b463483d50dfa1be58cab55c7f50fe65aaa7c8cbc31f2153f69a894fcad6b42744788fe2ad67361c70754438a3a510a9eac86b203e4f5470656b1811a33eab57c2331f695ab624e8e0aa6634cc443456aba0ae4ae470756a99c42549e4df89c12a4e124470553319dfe4cc26e6c7f5104e373489551f990d61ecc82b87b50712397ca3991f8ad4f3644ab05331887248d2a21c6170c893d3628e91f2a19f021c07c90669acf59548b15079a0f2359c8675669a0a221da8aad27910da068c09e8869246e49e48aa4eb59d6a58ca686cd0d10ca00fcb34806b1e994216079814502cd3376997886ca31f463c66e908517c14c4e43b8beb262539be3788e6e9e8f4a6c7a34d3b9a76508ca214d0d90ca3434687807b26614d2e9a58e0b2d4b26fc25289c0ac5b21ac85091471aba58b28aad155214154a6551960ea2f338cc8358bc917be2f6469d91792c6258f4a9456a3ab06517c87452bda57a218a70ac04d1c295a869ae8862ad3f393c2789058ad3b21a491888e5246d49c624b9270ad3709dc8db5699888a1412b4bc8690ef21e14b4ad5f324f137d66fa8874a2d7147481a86449f1f415c7c751f9a3f2058c87d8e31a38a4abab20d0e926e34d0c9b84eb5a2ae437a8bfc7f3104d3a8e7228eb32c6e2c1486a8e5322e64604ad092511d463ab45398a8f154e3adcb1c8b011ef23e048bf9635176e45b45448aa31d6a590457e918b230a38c4b1f8bb329fa2f34a9a918722c246448b1916b1d4238444df89c10942128c96856139c22584ab49c7f310595a064328d0b2d015a463ca86e70fe15a3e69a8d4128c95a361c5815c9d33150c4315443ac62510c74c568bacd6208ab44d0ed21de3b2aa02c03328095a1eb428ecb1a8234d48ee56859a6634f48ee56838e8a48b2a0bd41710d55a06134934eacff1fdc41756738fee3974772937f2ce60572b3ec87717d64e14a7e567b9cd249ba900cea31d5937d634e91b31bea480447191c8a6274c4ca7e56798f164e1ab3bcd5122a559d607d9153203e0e7c73a5673ab0643a2b38cbc3249159be8628862acdb21b43fb87b127d93e5e7cb916a9a134614544918b1546583c57e4f479e8e34247054e4d8e0e3932b35d3432aca3f0a822c87d1e3a4112b34c8652602024c99852039bce480ab33c12f1c1949ae923926aa08b21f482292230fea1f4c70556659f864bbca9f886cacc71c444175661a60233bc998565f84d209d4812565d9e624a5c43b56139d42584ab2dcd3d213d59660a095e2acaf0a6c9345613a30e45acb099160a0d33ab47518ea5141e4e6470855cb90ca572c8348fbca2f745ecb1856559d4245aab29c783228215bab28c3172a894d3e9a788649f9721dc02782ab1f95593e28e91f4aa97552c437564b8e0e592ab26cb0f0bc22c32b25c7f5105959267889560ac8f0cc41be54338a3a50ca68cc3c11a320ef27d2cfa510dd373e6e78876ac8b1474a194fa58a3a3e92b21d17127cd56c6ad8886e9fcf40947fc4dc788fa218c6e38877009e11dc72a82ab1f853ede74294209eff43549288ea31d5a390c546963b1d6658dc582916923022edc8b68e111d423aa4544916b1eee3ad4b208afd23164614718963f176653f45e68bd517a654d410391871d1e45847bf9190a867213ca194df9873209941de4d2f90ea099469783bca63b21f4422931c9cf3491437583bc9d3358f474b90dd1d313d2619a887d1fd60e7c8614e8f90c638e4747800d001e21faa9ace33179241ac7c8cbe31f215856b0a8862a56721ac9598e0a9f2333747a34dfb91f248ba97ed2fd10d5371e6e382af1bf539ee8bc963ca9d353a4854554f9f024f9e8bf9634ab631474ad854cf90a63ceaa1dc9f51d1a27caabac8150bee39f2a24c86f10aa49b476352978e2257aaa4ec22b2939583e75a96409f2f38447505335908e1fdc4154dc79b8e42fc4344dc79b8e11f423b848308da395499a8fdb026e48dc43493291fca3f0c1538f9707121ed4b07886d21ce162494b887504ee0eeab07cd2520493e5e153932926e6218c41188251d22434ca9b887d10ea3e5cb07886d1d4e382c71191f3211a5124aba560f90fa06a4b054f97904a434c7488863038a21547cb9575aaea3fa299ad33523e93a469a1947d1206209299acdc7266a171c3dd8e9110fa3c8c43588692c1e21b43088f9b10d621b4308847709063954a1d8f111fca533c6e5560f8f6a0e2423b8e552876583a748d3350f761ed42e385cb0712371c241846d1d22537c1dd93e710d93a46423886b0c2e3a44aa792fca66b4cd46e3848308da39ec43e8f2310d621a47c8886d1d4e18442d48e0b20ae42f46e087cb1e4621ac30885a9217a3fec23b8e550a6e50ec7e1953528fa07441de95eb0c6e))) (q (q (ReplayFast.packedGroup 6 0x53dc90984ad1e2a0c64a844df9a34a39b26c1d631234a21bc4368e6d034606a4ae791f510d621f46c187c3274e4d1c6fc8e5f0fe244943c087110e1e21dc78296ab2a1e4abc266912b1aee3c7272fc87d10d61f0c3d98e5f1e0a38c2892c1a910fa068c43593a70f86573c416912526b6506c7888e511b1e12cc90d4df990fa21ac3e184b1255e486c8e28f111cbe1fcc8a487391059360e13e91a510de21b47368869268e06a443e96312c660e241c3964b1cc2360c6fc93430e221c3c977887729ea388ca879051099a3d0423588629bf346944349347296658ca87fd1ab1e094496416935b034621acae781a9238a0624b5b90bd224a12ac78288770caa46aa6c1c86d234a21bc73681a310d621a49a39633035221f425e8d831e2a0c6477a9509283638ac0a2929c9b0721b48d29347096221bc1c48e611cda068cae790bd238a506cb45563190d24694437886d227658c46c188650dd61ba49fb8875070a0e1c18a83bd21fe21ac09e81a31e7e37e4a20c397204a3594a20923ea1ff21943748875062a4fdc1c383890da21b7c375913b10da43fc9a187150e0e1c4488a8877284208aca15846b10c63f9e6978fe6a1ff21948d28875062a0ef47fd882d21fe21f43fa87f31c16415c4328875062a46944368e6d2736573c85e92f125f647147f18f112836107c2b0886323fe00ec0ef822f1f6943fe7cf886c9b07360c37593469b0721bc73681a910fa068c43595cf22764d1c37486df0da24fdc25d84b5097e21d41c48387062a50fcb258e611e2a382c78490bd2436360c3f991c50aaa3c4477181670ade379c87f91a900663abc69890251fca393c00e915b1f6958c64789346a34b4694b188f0100f25632b18d1a52c6221b473488692d4209f44328eb90712058c87a814726e63bd499488271a4a54dc43a827126ce40947048877053e038ab50c8690a3a145c432965f26d63f9443b8e4f1e7643a41c490f49cd321a48cd8e690c8a573c30b96a12c660e2475c5633877643d477a4e698a3a145c8fe8fbd10ca3c5c9ba8389070a0e1c79d887726d649bcaa1914f27de0c64773856f227a1554ae2853b2a9a05140c48d5ea34b466cb1892bf227621b48d286452b9e185c43e96a10dd24fdc43a8389070e0c5479d83bd10ee0e44730926ea24b39849b556a19d8e2194a8d8f172bf24dd41c48387296655ac7309343277e453c97751a5a2761d0c4788fbd10ca3c5ca599374a57f44ec72a8087011a01e4039886310ca107c28e92bf0dbe50ac7f188751c4a0c5470483bd2a3b3fec1c8887d0c2e3c1289dc283227558c6b1886eb0dce21d437687e910d2219403c91b710c6398429c968aac63466cb1888690a3a219403c93c10a2e208ca8e968aa7830e243d887e721ea15dc78892372cd63814413563190d23ae48cd8f0107121ec43f390f50aee3c4487492371c0a4dfc413551d9db64f8aad1c1a903a13b6e9a187111db621da7fad37310453ae64348f3b10ee3c044118e6126e64d0c75c4f0180f24b144324d1d9fca34747e156c3a60621fc1a596c2a33721ac8cd8e5500f20234043886510c6147420f92bf258a51bcb648875248a0c541dd8e791bf2054c1c2839310fa5914436902510d221b443585391e0215e47b28d651fe9470e70491c326253fbe7f783c4aa7f013ca9f88630f0214e4ad1519ba33621ac434951d2ce621f479181ad2c62058c0ae90f5246e4dcc2c4882721a64f048d28e2702065a848925631871258c2a8ec86b2336547473488652c660e249f2816320525a1c80b914302da48b413a91e30a2e382478b963d0fee40fcadf96b8ad0f21ac0ae81632a3a39a443288692d0e21dcadf95b921a61fdc4318103278158ce435919b2a3a39a443288691e7621dcb199687202e39f2b43ce7d10d640a479b94a50c263b1c28b8edb2d0e218c67d967b219621d2b19d633202e48b43a48822ac6758c4435568790d621f41c994172d0e3822b18c8691056208ca0c937f2b8a43a2a8ec8690a3a5914ad8864521f65294a4b951d071243d491b937320f717dc413567b84ea0e1c1df551d90d23cec415887721a617dc8619237061a0cdc1c2951ca33721ac436813d02c60e241c38f3b10ee466c730967aa33721b409e8163070e0e2443495c51dea466c4368f01071220acab59537228e37e443a5405a80a218a759d3731d7341449f1519b827a058cae2919b2d1558f61c4815d2b0621f41c9856f22bf0e2418c87e707813ac6758915ea497492c8af4e579d62395a75dcebb2c7958eeb1d8eb89c8b3914759563fac763aca721ce43151d3aa67218a8cab4356845464ea19d423aa28bed17d2c7d3afe75f907a9d7b3af4b184e379c6e58ca71ace352c693ae675c96369d673accb1b4eb79d6e58e2752cea51d595b5e4338e8d23b936066c0887cacd71c54b355283818e4a0ab3dd67b10cd4e0e32291f2ad9f5b3c4335447a88e21f29e7d69d279d566eacd88669a17342c9c1544390c2510ab6ac845288559d6b3a886a9fab36a47ea4fb39f6621a267ecd2b19f956cead9887cabdb2134af655ad84d256b2b68d6d110dd5af6b5e886e9fd3213ca215573aae6219aa5bd4b710cd3a461578e90a7e736ac9f953a3888a4e8aac9cddd2b253e6e9ce886e9bbf377c7cd5589ab1221baa40c03729014e9e42093a6ad6b5ad443256b1856e) (ReplayFast.packedGroup 6 0x494a75dc87d26ca15bc3d0969326b641f48af5067a9be21b28d2d1a520ce21ac4368ebb01f60e1480d4ebba34a0c5c4368ebb00f2219473a906710d6593c894808710c601cc0468e552cba1b7c73c8399083e40947048e25233e068c80b922aa33f21b409e88651aca467cb5a565d9d7601e44328e752c9e021c4318e55083e4782833ce751d7601e4432964f20ce3c0403c88650dd64afaa8ece252a3a3822833d1f51ceb3aec03c8865234a04dc796505f90d60e6482f83bca8830464a204ebb90da469475d886b219a0e2473a912920ce03ec07983172cba208c981871526860e2479d887710d604f49378cdf1f8647741cc804d017a400273ad1a510da3aec435812120cd510643594411ce93a0643e8f6b1d02357aa67d55f1ede533a75dd1a510da3aec43293451b0640e484283171c2a4d0c38a871119be3f0cad691dd10ee01348fe8fbd017a3cc466d96c2a68b03ec1c28ef69c2b21a49ab88751b0640e44378865210a0c5c70a851729664e3477b886301f63a0ca4a887d0c2e48e270ad35710ea360c81c8865210a0c5ca59938d1dee218c07d8e831e6238549b580c5017a597cb61802f1f7940e64378865210a39f481c95cf0c2e4d0c38a95ad23ba3ef408e8ef702ce0e149379465832656ca81cc86f10d22194842935710ea39f4ae7861729b6145c81c938d1dee218c08e8e831f7a597c9b55039870a40e493790d32b6549be1c483871e7649bc43b4d8390ca4d5c43a8d83026e21940e881a7210a0c5c9a187150e22337c7e195ad28ca21dc026951b03123cc40178163070a5b0a6c1c1372b4607448fa8d8310c657f443491f51b06218c80b9085062e4d14a5995eb1e62058c77b937b031203ec9b58e5b088a4cc4822846f1afe3ff2998c7b32ca157f628b94b302c621a40c4936b26893aee43691a5210a3aecafe886f0a3a536c18b93f7266221bc28e925b10f957f68d28ebb10de1474a6d886d2bfa421418b9331271a057407d94951ed621dc1bb965d05be08bc43195f125d94cc61c483851ed65972afec86f0a3a496c43e4ebba34a04dcb2795f89b0752cc9c651a590da46946c1939b10d5360e6c1807910ca021c431841f1caa5ad424991a510de21b475d838927ee3c0428d8f4d1f3e21a429c94390af23794afe85551e224cc49ad92f89d77360c03c8865010e218c20f8e552d6a12642478f4110453e160d495cf1cbd395e75e8e5718c2459c73dce7b1f0a3aea998c41f266242442bc4d83a34a21b46c1939b10d5360e6c188652c6221a443692c326861c5438387110e1e415443b90571d56404c43a841f062a5ac443194211ff2099481252c39b062194961963110d24694437886d1cda4e9e0d181a92b9e21f472f87c3274e20b4b4887f1267e4d6c43a83190f023c0c0b195c51e225aac95c83b90af23ce42548863235608bc01d93baa587469443692c3273621aaa20c86d07325102961cd8310ca58c4434886d25864d0c38a87070e221c3c43b905720aa404c755841f10ea218c18a96b104523f9a82ac71110ee1c3c3838715268621947a6937f2156477482880c70312218c0b195c5083e0e1c82a92a31c114b0e8d2886d25863e7c43e5633870a0ebc86152c39b062194b188869234a21b4961838902c643d4b1991c5027a3bd41e08ffb1bf221948d2886d1cda3e7cae790bd1e0a36f474291e09bf30e240b1813d238a21bc28a851b0a1a3d346fb8f9f031242f48168fe526d63c1472788771b721ee4a75920ca58746945b68b3715ea2acc54090932b4258fc582886d258649446c189d910ca425c7088ea514e62a245548eb7160245d48ab90df21aa45a48c0886f1bf2068c5868f791f024f9c5db916d218a061c54c8aa32c1e2bf48c591851ffe2ecc5e6918f031205148e2814710d258c44168cbd19663b040d48e3d21a23ddcae787f3265a32747308a0f23ba4dacb2a887717d2458c8c89161230e38cc8358bc917be2f8c75f917b1d2e0b6c15396cf05ba58cc1c292d319c2492c63190dd1cf62f64960841f085a218c43a83151a5d4b065ea8bd30cee4b044329013239a125424992d12122585c90987d11dc543166c1886510da469443788692b8a3bd40b1838702ce2db45599631105a37e465e8cb31d8206a471e90d11eee1fcc3fa8e61218a107c216886310ea00ec1178d2f204a3f9413b801d1f694316432886d2b8a3bd40b1838702ce478480985790ade1264788878f218a21d4431822f1a5e40947f2801d003609dc7da4f77966e2bd454090932b4258fc582886d258649444ec8865212e38447528a7315122aa475b8b0122ea455c86f90d522d246040d18b0d1ef23e049f38bb722da573c0d487f30fea145450796551eee583c57e918b230a3ffc5d98bcd231e53dc0b1941b070e3bd487f8e850fe615e42b78f110f1e09dc43a50ff90ca3c5487f841f085a12b44318875243600ec7888561045e4eec8ff50ff90ca1454286851b10da15e42b78f110f1e379c43a90ff213a488c114926f1c4634bcb3752239bce21dc3a08751244646e4901843f1b3e424287fc4a721fd53de28a8b0d2b9e2a048e281450312061c7f291dd26d62a647279163232245848c38e3320d62f245f182db17be3afc9968be922f63a5c43b850d0a363274b19838525a63384925875118c6412486e8e7b17b22f4c96086772122)) (q (ReplayFast.packedGroup 6 0x52941e083892c023b9494b85f710ee1c549a190512d3a218a76dc8692c563b6ca80886329ea219403c90f91dee21d474183172b06058c692956526664db2a7ad19b29ea074480b851d0c893b6e8cd83892c024a5c73088771db6219403c94d49db753d489a4ff9810e3fe289ad19b0a3a074480b8644a9eb04dcb154e4d8e1e1ecc411519bac5621bc09b91f4a9d353a443e562bac56466c72654d5a68621a49bf905129a959ce20f842d10c6373c43a4f479a2a05049294e4d9c9a4d1a926cbb717662f345e38be325a6463ca7e8ce1249a38747a354fda5a63834a7e8ce09c9b58ac4358dbd1c9a21bc736939f234e21f441396730e1e3954043807929ea44d2b15cdbd2c561844322851d10ca01e428b88691db643a487392371c9e4dfc2c48fe51f86208c9ae88632d3641d6acb91af10e93b6e29c904110c63b6cb00535da6ba41d4aff562bac564d1c6de88691c9a3acca07904110c64ca491b858920a93ace6de8e4d2c021c3c82b8eb31caa021c03c9135a26a5ad2759d60107123cec43b8e6126863acc434562ba68e560cb155261a4c242f2b15cdbd10d2393499492370b124154431808721d23bd4b15886f02c64714736937f21f605c441193b107823fecb5b90bd0f72415a9d8c7b11e224ec2b15c08726e6580282ad0e910d2443420f94390af23c446f2882326861c3c82b8fc31e1a3954b5a50759bca44727d7cfaf0fe641d26decdbd10d621b482a8865268e01e4b13962b0712560cb3595eaa0ab4154ad8886d1b7a21ac8678863234a4214046944110d6419c7d254418a3a21b443590cf10c604f4b14944120360e14436956b2d3a428409795cea10b21ac436813d210a43341c483851f4a55ac99390a12d3a573e09893d4a0ab36f4435939b10d95106435886d027a03eca204dbd90da56c46de934720aa3b1c32295cf026e074282ad5b1062e36f4432807910d2415489d8ed30e8652cc1dd5055a0aa4694ad88dbd10ca01e49ab887510da4d1c28b9345210a568c73e95cf0c2e46cc1c495011dee058c43195831d0655949b59465217546ce43a91b30a2e401c415968b1db637fc4318df52be5568e43695b11b7a219403c9347234a41549ab8875236618cc09b902b2b4621f495e83892a023bdc43195832cd657f295ec517200e5a2c76d92bc9b7b46946de944310fa3e9443695b1026e568a6ded1f52b6204dc4375087a99640947f25055863256c42b69055210e36f472a808d00f201cc780942b2d6a219436f951d1cf136f684391a50f2621d46de82812be246644344dbda0aa56c48d2856b1b7a44ecaf88e5e9b7b56c48d288650f2215b42b5831910da36f472f508790de56c409b91f4a0ab46943c988752b62415413b851d210d4156ad8886f026e47d275dc18926d556c6ad888651d763c5c4368079268e4154b5d81d12d414d7e18c879107755a867de96a11d8d5aee4328f1710da01e49a390171f7a39f4b5095f89d7756c44328079234a3aec0ae95830ade5aec889879326bd3aee8d295b110ca01e49a38389233221a2ad8d5b11d7641540e84ebb9d764154b2790170c894ade9c092b69d7747d482ad05500f221940438863083e023472a886d1d7621ac09e8f650a3a51bcb6496291fba0e648128d651aae48fa7b2c86d1d764e6c4354d5790ca21ac8f096c922761ba46ab8f6510ea34147068313070a0eea82ac86d1d7621ac09e81630712059cac18e5f234958a60d196289d773aec043886300f2219472a841f20aa1474a3792bf2589415675d886910de01e44328e55010e218c20f96b50932123c7a091a510da50e429c936520aa20b48af938b1cd94156437935b1cd93aee75d8865234a41541c4815d272a560c2b78f171d0a546a82acebb268e46948cc88689d7746941b88ebb20aa50741c4886927823a141dd541da34a21a48ccd1991cbd3aee8d2837120aa469475d815d071250743c9856f233221a2a0ecebb02ba0e2482a91a510ea507472f5199a00e466429c93430e2259a4431541d86e60db443490070a724d0c388941c9d77415428e91a510da560c2b791131d7657c489d8dbd8f2621d41c495f102c634949ca8271028e38248f090131c4a36f482b4ebbab06469472fd1992d15415673691a506e221b48d290551e7e21bc0d495cf1cbe059c0ae83870712051c75d841f085a218c1b98d2f23325b3a75dc86d20aa05741c4886f0352059c0c495cf238a3cfc8d2886910fa46648ee93431d765a4c29d8ee30fa2394282ad5831dea41529c5c1a92b9e4d6c9c5887ca0ab560c43791a510da415489d86eb1cf20eec7fd83891cda1ba443a86d10dbe44ec0d181a92b9e21f4782964b24363c24705854d0aaa4d6c87b93652702107c8ff886303be00ec1b98fb4a0ab560c43791a510da41549cd8f9f1cda573c72f95ad083e10b44319583234a21b41b9965d1a5e44a2ad6d5cf10fa4d9475d935b0f424d0c38a90752b5a3c5272fce5f10f9415643791a510da0dcc82a939b1cda560c8d2886d0352573c43e93a7083e10b4431965d225234bc72fce5f2af5597643a803b003a3a147da51299cea3f9407191991f4e0e2443b8163028e3cda9d3d0131ae23aec24c8f40a0ab4694434958310de21b428a8df71e9a41547cf93a71d76107c216886310ea34bc01d8e751fca00747428fb49ceb031c0c49025070e) (q (ReplayFast.packedGroup 6 0x4cac0b1959528c221dc7a990e8a8c32194a308e6d233621bc434838300f24cac15d8339222d51868cd922b0706219403c88692b2a058c28b94611c9e4cac87454619f863f9415082b9213d5656aca8864ab1314748fa4f53a0860ae42268e4f20863f94150909e9b9f393c874522ba33648ac19c887710d2373c1f3904310d24104874522ba4563d4c3759589258a373c8cd8869208251848f982af222d51866e78f530dd65624962946110da433443596d52c4d51866e78869208251843c6878124f151869158f530dd6562496296271b9e058ca30886d027a21ac3e187f1027a45ac7c291f2a8c33d4c6e7919b10d248ac82086eb2b124b14b13943323e60abc88b522b9ea61bacac492c52c4e373c437922b206a058aac4d6271b9e56247a9919b0a3a146c286886f28c21e043c8878d0f2a21d443487e31e9a37dc8208e5903524e6c435907f258e21ac6e795b910c6021c0b191c51c764cfc81692f9212141fe43b92eb2c5645947888ed90f4e41fa72cd04124f221b2a14c539089243a2a30d19b1ea61454ac4962710d250e4431808728c221dc6e79429208641048745429ab123d4c8cd851d10d250e4431808710de373c15082b91e9a37dc8208163204e15bc77a91c510ea12b4a1492aeac4f21f46e7919b2c4e0f2c15783e8ac4f589c3c6878110d2373c436904124f1589eac48f5310d2373c8cd90410ade43a415796269b9f0e0c8cd539da73a21bab13d0432ce54f7e43593df1c1d3d4e7a996270f2a21d44328079233621a415790412d464ca487488631f86410c8198dceab0b34b49035405a80a21da7a9c3832335548e4df89c12a464c92b13d6272b12466c7a98e6d10d2219403c83832b0a410488b833910ee42e47a7511782c6471487d83e91db2062c7b4932926dd3d4e7a9886b10ca01e4ac4919b07063d7cac1958510d2445c19c887721723d3a88bd19b07d2445c87486451c9e145c7e1558590ca01e415082b92b093d4e7a988652c4e01e4ac4919b07063d7c72c95830ade3c5ca8d91e302da0744434813b026a43a4a2f93292086218c7e1903305be43ca7a9c86500f256248cd82a105725612b13d62710ee21944348f53233642e41c1932b21d154fe6968d311af53d4e8cd82b90542219403c95892b0b0e0c4328f5f02c6504cac19584ac4f466cb13886b070621bcb1591171cf9589e434886523360aec03c95890706589c7a9886d2a7e3f0a786c8690a723c348745589ab125b4ab15c2bb06720fa2ac4d5892c56507cb2792e91fd221f2974c86d03524ba2b51d6a302b93aee75d8162ac9f3cb4b15541fac565624a0f81372c9e5054b69528ba66621a286ecc5f1cf64372b16cdc522215626ac4886b2c56466c28e962d251621b41e892d501e603ecb14886b027a4f5296ac86b2c524b52945d62b2516147480b8f4b29b657e2945d62b0a3a4a2c94694db01f603ccb16886b233659d4309926710fa431c7b582d7288d59d6b15851d27054a368cd962b2c5a4a2c43480f910c6560c28e8fa52c8a4a34322887d10ee43ec93395652cea4ccc0a794b6a51758ac28e86eb25163c040ae528b8706466ab16c86b2c5a21b409e928b228a3cea945c38323353cee435962d10da04f479d928b2c561474a6d8d63202e068c7a5562d9e7621a407c886301e6560cb15886b233658b47a490171e965a5c19c88770892469c7be5697a34e5a5a7a4c86901f2218c079958323360abc8e083e910ee3d2422487f71ef958b61c1919a9e7758ac28e86eb1e763c040ae4f3b8706466aaf6cec70c8a43ec0e8528bac561474435919b055e4a2c07d95ed10da04f4b148f3b07d24514b164f3b8706466aaf6c0f32bda3b1c32290fb07063d241f4545f90d2517c874528bac561474375928b1e020572945c3832335358e07d962d2142451c6b1928b02360dea6f4cde910d13df67be83390f62598c43b5697a1920fa2b15c86910ca01e48cd962b2a023bdc431958328be43a2b15c3832337466cb1596971e76219428e864521f604dc0e84f3b9e7658aca8088631b7a466c03c8ef72b063b6c28e969d21d219149bf907a9db758ac79d96971dee03ec079958300f23b6c76988692a02218c6de94cf266643a443b81371e1a4dfc9b582b7053e3974693966110fa048c6fa9494ad2f5a5c9be8864ad2f4df46de96972da221aab4bcf3b2c4e36f4b15886923363b6cb4b955f10ee01e49e88e4d226a03ec0908127292939367268d80ad2f3cec77b51359e7621a46de8edb1c9a466cb68886b2c4e44d46c0c87d0c261fdcaa08e5d245a1ec46c05135ac563cec03c8dbd23363b6c43496d110d64f4476991352b0603e407d9333246e43a487388630b12393cb4b8df51a1a43b4877914d0f5e3dacab786132d0639728a6d14d271255ba6fac869246e16246fa914b0f6249e289acf3b1ded596643580932cb141aea31920a9c6738cc83553d181e64f427a5c51d2471360639c8d809bd343a49188de91b7d3cee6de919b1db63cec7a5838907620e14b15956b265e39f443e901725ee3b4279dc3891e7621dcb008e61226a219403c94d4a26b44d46de962b23363b6cb4a838907620e14ab5932f10fa04dc73e901725ee3b42a31d4630cba36fab4ac1371e95442e8858864a29721a443a8df522965a526fac8750ef637d276dd62b062e3b6c6de919b1cfa) (ReplayFast.packedGroup 6 0x4fe688b885b10a6211443e8f9f273e3b84434886d21e221ac1b48cfd11fe0e2441287fd262221d413b83bca8b321d4435886900660a04a1f8eaf1ff6126c90d90bd0aaa17f4771923699fb3f14431886519fa0a048db4cfda22e216c437884510fa39b40d4886d11fe3b841c48853104a1ff48cd83691f8a218c04393ef19f94da67d393291fc9485e90b886899fb21d488b885b10de211443e88651cda06a443688531dc221a40d690fb026a0dac1b490f10e9e09f49d983bd228233f47fd936905d53a8e5f48877156621a4a898e45160a394c8ab90df1f4e43a491b8a0f088615f47514fc5a22e1d2c7e2519b8ffe20927e2d117221a21a429c93292b7221dc3a98f01296d588e5da8f81230a2f2c9f38fff231e2ec4b1150f1a22e216c437813720113b8688b8ee1108a21f294fc42d253d3b86770911710b647d2770cee121e23f14a1883912336516418a83bb04e2382403993f910d241041c9886b28d621941c7911710ae4ca491b8271062a21a48208f5f02c64424a0683e907960f1c4368e0d0b125b02a06c2bb054221dc70495b919ee218c93d8f6b06fa07d40fb91d09dc3214c88b50f19f8a4fe4878886920823b8443a940d085a15bc43490410f1e1e0c93c8f9f10d95036437940d1cda0f041dd8d2503524e4c43650f190b6445a770c853222d4fe67e2911710a6216c42b886f062e04dc9fc83c09f8b0e0c8cd4f1b9c120514ad94e57a1ae395a98cc86b1bc24c628cdd19b1e36445c4298fc5062a21d418b831910d24104a06842d0add5036434904106de0c5443a83170632219403c815d02c656546819329253a15bcafd914123c609d467893672819466e88b885b23e93c6e88b88531f8a216c42288ff23ea4efe1d683b7070e0e2418a8875062e0c64437887d06c24efc7cf886ca77f21a409a887d104a434c3fe93bf240e06cc0d6886b22824c442b788652a36560c29c80792742218c8fe802d1a5a550c7048d3305923c6c0714fc5a22e214c42d884510fa215c7e283c127f2445c422887d10b6466c7cf886ca337445c42d8853108a21f47e283c1077634949c9827710e95b0671381031e225b04431539390de21a482092370b12162c09b839310d60e3c988922b10ca57ec21280791cda09d4431815d02c60fcc1f6810301ee504c9b38e0d272621da7e2d11710b647d47e2919b222e21a41c4885b108a21f477090f11f3e21b2878d117108a21f41c9886b10b621bc42b813711fe20943fe931110ea43c404388632b7221dc73683f322c943c688b885b10de215c09b884510fa0e4c43587fd262221d47fd90f121f60fcc8b28877208643a429d96b7283543c688b885b1cd93b8688b88531dc20ef29fcd1f707e60dea7e2d11710b6214c422887d1f8a215c1d78e6d05ba4fe2988c42d242d3f1688b885305b60ef290bd22b1a8f14ec2978f0d9e2246bc2b8519ba22e216c437885310d20e1c1c48857108a21f447f886500f247d473693ef1f3e4e7c09b8d0721f606cc436886b104a1ff43ff919b1e1a218c6a38ffb075e546c9fc91fd236e3c5c016823310ea48acac1853b0a5e4fc49d08f11235e382490b84a5093e3f1470591c70c8e21dc027931121e1351e88b88531dc20ef28cdd11710b6214c437884510fa21947cf886d071221a447f88250ffe1ff442b8e6d21f647d409b939f00f24fbc8cd8ffb075e0fcca8d93f91e2e08cc6a39165006621dca1488629a8f219403c91fd10d621d49b4922b1f8a14ec2dc849f1e22485a8cdd11710a63b841de536990ca01e48fe886b10ea48acac1853b0a5e4fc49d08f11235e3cdc90b91c9238e21dc3239368a45715bc87391aeab1321dcab49108a22f21a488b83192b1248ac043807910c650e4432522b90d248ac8cd8383222e410477a522ba45609f4432522ba22e466c915838302ba351c88496d510d20c64ac483bf1a9e38347f5838320820fa41e795990add5b56157919aaafb0504abe5117a22e466c9158383077644ec78096d5233648ac1c1816310d241041dd913b222e50cc432968f19ea43a472791d5089a13d4819967323c15a3e8cd922b07060eec13688692456466c1c18d2507765b54b478e8d067221dc8208fa725dd3a368cd838307d20f4c767568fad1e21aca1996d5233648ac1c18163238a44244349041077644ec69283c121d209b47278865233638247128e8d089a438c81996729d1b0e0c8ea8d411d1a0fa4abc96111fd550ce8cd922b07065512b47d19b24560e0c0b1813d10d25b5488483c1072e3fac1f4839310fa05bc0a091c520820eec692968f10ca50cc736568f84ea39b47048d172d1e13ac87456d5855e466aa1ac42d0f2615baa19c393027a21f4a19886cab130c5c88b919b24560e0ca3a8f0123360e0c43495012d46218aa30d4a51cf9445e4349117010e218ca30942910ed5186a309117010e218c8cd922b070621a482095890a2a0aeca1a8165024258acb6a92531a4a0c647e656d59a82373c8f45435a3360aeca309117010e218c20f808d0a3a48ac4378e6d070621a48208df70a2a4714b69962b1db2062c43690e91c9e3da46ef91e909b2135ca1a8e8d105e388c6928e0b06321ee4a3f8574a22f5184915919b070621a4820851502c6445c43b96d51dea3492b6acf5321d1445e15d8fc31c9e43a2a30c869233648ac1c1886500f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xabc9498cf910ee39aca7891c09e03387443280792d4541861c18e1ca1b35b4c43490d91dee219483080871e02218c2898539254e4bd495a52a7a22e387415790c11c9e43a2956d565298939be043886310d2445c70e82af05ca49f411988751cde1084115887720864a949568535254e412c918506182ba43661c18e1ca0df405c8374ec190de4b6c917906f8c2241ba99ac86d028e051499a55e59c1611e4af2509f89da40fab42c16723ba5a1484f5289a5120fa2a74d4e91d8135166a28ec0a15342a47604e3d9c7a3b02827c5db1bbe3c42913d22710d933ae88b8877055659948868863009e038c675904f2b0649e443650dd8bbe3e6274bd0d71d7a3a5c63090dd21b13b7688b82a704d60b827abc6112d7933c643b871d1dad387688b8e1d19e221a47ab9041204e21d41178edd108221f483090631a2a01cc68792529dbb445c76e8cf11eae38744349041204e21d4117886f1cda43ec99f8073010e41844319439083e1e043c6857924f221b49cd886b1e224d6c8a49081211638049d19234a67f3b746788f571c3a21a4820902710ea08bc4378e6d21f6058c687887d26e6208c41387b1267d343e88b906120c64ca46878cf526ce4d040714f579dba5afaa5bd583265252da76ec86919e249b442a8e1d1dba560c7ab808710c6524c962841f1e0e4484ae45493a22e21a4678926d1eae39bc43a822f010e218c03c808d1caa387476e885529b60c6ca49837506ee35648a98d53083e478492293ff1a923b127abce1d19e221a49368edd2b06215488b81631eae409ca2488752bf2191411781c5246e40d49b9887d104e418486985f720dd3d5e70e8cf110d249b476e81631a06560c42a950101f6536c67c94931eae21d418d83771ed621f481a95f924713d5e678886924da387476e95832a02218c7ab929310ed3d5e678886910aa49b4a6d94931c3a3b74ac1950119f2058c8e282ab1eae21f481a92392706345c727954b2cda3aec09e8dcd23f259e2b36d66d10d9552e7148e9d22a5345e9b780e30312345aa49d26d10aa524caa54cf990c608cc117822b10ea21dc37884210c96112495a8cf9246647ac3bf878b1c0e4a8276ec855222e05740b280731cde21d4117906110fa40d432254b7aabe4ccca5b8876a94f40bca534cf190d23874432807902ba560c0b18cf110ea3b7443b8795252643a47d388631c9e410cacb8fe49dbb3874432807902ba560c0b195651db959e643196791046553427b8d92acdb59b4aa04edda22e01e4155822b1dba0b8473580e304de596a70ec3891c3a21bc8048e6d21f64c944348e1710821fac43e909b273e3e7ca1c886b10da218c0438cf71ea64a3a70bd3251c3a21bc88b8869071239b41dc909b1c2e57241704e17845e4bd443a86f1085a1fc4a84935b10554c9670e900907722194a8d8f17264a560c08e93470fd615ba992ce1d10de0ee488b886500f247f473690fb070e4e840b391c502da4d1c42087e110fa42f4b2b9324a66b40bc7404e1d9c3a21541dc83870712445c9fd887710d249b47c595c910460b9c931871710ea39bc7e191dd266a059cac19328a66b215499a8cf51c2d387642a83b9070e0e2488b886500f247f4a1b88772baf445c7c5947d2bad43c61c38389222e51f477282e70fee385a67bc86b10da21a488b884110fa33dcac193732652409c91b8825233621d470285fd20c243c470e943929c215dc959886300763c448ff957f03be21dc8e882ab19e6038a67bc86b10da21a4420887d222e059c9f88ddf21e24c44a1c887520c233dcaed94dd0a764c6477154739ff620cc8614cf1a22e219403c9301045e536413c8cf128e535d66ba92049a5f560c0b35491ab6a52447a14d21a92e430a7a9c869085a4c4490b9371256151c6431853928e151ce1538eeaad7f21bc09b9008a66b4cd4b5f947310d9445e88b8f53108a21f27a9c8691ea634846978cfd1dc2562443a9431071e3abc43b942910c6021c8848fea9d5f33f419c8ee0ab1321946978cfd10d234848208ee106720cbc19a9589282134864299116ac772a9cb1d4d2d94e6390a7a9cd2f19fa3b8403c815d02c6352c6818f53065e50427a9d11719fa34bc03c816302ba340c7708d4b10d24cac42483391fd63dac43b942921d2218c7a99043262a0e741ef92071a5a34847574d2f870633f2878c7df0f021e349ef4cfda22e216c804911710b6211443e8cfd1f3e21b267ed11710a633f47708369077621a4878884510fa41041e0839310d634bc91b8589262209dc43a50699bbe4c42697d54510c933f688b885b2012445c3a58cfca42f485c7e2c7fd104933f667e8fc510c6021c770911710ae2acc434836b06d2214c1c3838910b621bc7608cbd108a32cca748b6d10fa23fc8788a8115ea43547cf8e6d273e21b459a90fb10d62c3441295131f0e424c84b87fd1c8a4604ad09311160a2a9c5df8d2f1ca63adca1d91571602494486f8f79248e3e049f38bb7179651644ec906914e62a247948fff17662f1c9fc8ffb281a21dc5f496c121d248dc7d38443208617f42be8a0f211a40b485e95250aa6124c74a92d12ce15b0643595830a764fc4728540da22e214c9fc83af10b621bc7708fc510c633f4422887d273e21a47cf886d1cda43ec47f8389104a1ff443590f1262251648cd808706d2508402790e3296d) (ReplayFast.packedGroup 6 0xaac9ff94372a925992b10d2eb108e0e141c394cd2452442c0a8887d10d6588467f80f7292e578c4319017035a33bcadc922f10ee144c9b55621a5d6211c70e83872a36442ca669583070a21f442c8f6b240e3bd46ddd583077a5b1c13b8e85024221d42b787830f1e49e2914d58310fa445c8178eed240e08ac7b588772d4703dc70fd29310c5442ea6695831c3a219413e910b077a049478b83190add5336975884702ce0e1c1c2887d222e53347fd83af07260e441c793fb2cae21ac704887720de052c7068e2b028e21b443496c126cd570625395c0a99b4bac423914f02ce0e1c1c294cd06320c5c18a83b710ea4504955886b2aee051c837814b10da4a7471588692a125b0477a557790fa445c81795771dd94aae43e8141027e4aaaa66d2eb108e21648a78e1d02ce47141c38385071221f488b94cb077a491413e82771d0a533443a8e1f0296051409f908d205e3824776886d10d63d546bd8e25046621dca2288692d46377c91491af1b76588493e850b0a32518aa66c87d1ed6430c90382d3059e5a1428994cca5573dac95554b990ca491476791e11c4a52e2975d2eb1aea21b4b67808710c621a429c8e1d00f2219477a808710c6107c0398d2507764914aa495652b355b3e97596cf02ba560cad256cfa5d635d443695591c3a0574ac1954510ca058c1dd813d028e491474296cf10d615e4ada85dd1f31556670e96512ab20c5ca808ef702c651d41dd887510c610840a395492d9d567688b959d05c15b3e130826d2d9d35d66ba8079010e21944318869255a0c6418b9438a55b38744348d75010e218c03c886525d6445c1dd924504ee21d421090412a924a9443b822b255935d6975815d2b0656949758d7510d159de7988e9d2ced35d670e83bb04ee21d40ae9583246e4d048738589235e3a142b752eb9c3a0e2488b92eb00f2021c43288631aea21b443495c90a723bd478093a321d135d66ba92eb00f221940438863083e0e0c1c4911710d25724b0585392872498c830857910ea21ac2a68f93105555be43a887d072655bc7b5835f1c3e402c8d792ec9e7f54dc43a52eb9aea38741c183870712445c975886d1e7e575c43495c92922498c85592ef10ea344413095751e0210b48ae886b06323bd489e887d0ae214ec2aa954c9e7f4bac6ba83830712445caeb88692b9251b49318875085a3cfc415882322464dc429d852f246238147864f3f90da38741c3886b1e7e04f4ac191471dea417aabacf3f0732560c77a83bca5d735d41c18389222e5724aeb926310ea582c43e92eb29223f0c727882310563d4c918886b1e4655d2975cd752bae582c70e9117071257249318875070651b497595b91ea6218c9e4886aac170e241c19540a5d7445c43b93fb075e0e2443495c9045639ac6ba95d728da0e1c43e96331da23bb40a5949706ca0d74ae2861125d656d42aa9664ad8f0ef41698376a29f21f470e911710ca09f48fe838727423d7c775902f27de453cabbc35f240d575e1c183870712445c432827d286e47f4aeb88769aeb387418b8383070e0e2488b88692b92498c43a8d7510da55dcb63960b1caa01cc03c808702a6218c88384211cfa56d49f98e6f27fa20ac41187f529ba21dc8218717288a192c77d90571c163fec98b54dda22e08ac860853929b9582e18b83892b9235d443695772d8e0e0c1c3960b026e0744a48882323ba4dc40c48d2f21d15b1e70e83171aea21b41c3886b1cde04f473e901720be451aabbc3830712445c4329577286e3e2c43b4d759c3a445c1c495c924c621d418b83831aea5b1c30896cd026e39bca48842d104620ac9978dd110fa46f472a807300f2416c8788f55075e511443b51bd9c3a445c18b887d2996498c43a842d070e0e248de928b23ba4dc48e2968519ea43a41738f5504fa0ebc43b94450e2e157c6e556c7870a21ac73796c71cfa518480b947b1a4139be1c18389026e4c9c0e84d75871257246ba4f0184c20ef469582e6aaef38741c3886500f24fbc9775445877a402c767909d1c4a51127afc387222e219413e96571ebd418643e905b20c14d06434815d2abe4d049454ef79c3a219413e8ef72a8a048c885547b9cfa5b1ca52947b2aed4ff6436887d03524ff2883c86d202e185c9fe560b9eb239f48ee90170c2e582a6bac86500f209f494593a121e1418643e83931f8e41828ded28b02cd511682b87172889546e436813d10fa06e49fed60b1fa5570625791aaa0c355dc73e4e1da22e38741579061248a570447e8f2f10e957068308e1d055e570403c8f0710c93d7e9d08e08ab83445c83092451c3a0abcae08f2f10ea45042b795831ebd570688b9061248a387415782e1046657049ff8f2f27fa21dc43a951b1dd246f4431864b10d2410c6ba95831ebd4a2eac1928b220d418688b906110d238741578f011cde01cc03c808710ca218c29c902724fe21d293ec2e524fa08cc43a842d19c939be4348e6f2082418470e88691e02445c15796730f021e543c692f510ea39ac76e927f297a33aab39d11721b20abc2b790e9297a59cc727887710ca038c9fd826f1e2e35046934e6f87063872b51c4e72dad3c0670e82af1e020fa4434904121b13c061c18e1cace70abc2b794bd2ce5436619c94bd10ed4186b5f885520c2436407c88632b0621a470e8f012d4639bc43191171c3a)) (q (ReplayFast.packedGroup 6 0x416c0ae91f50776047c9ba53679c3a477482d815d02c6560c8fa82a7055621dc9b383bb023e4dd418a8874a6cf09849b353759c3a416c8a09374a0b7445c82d96bf24c621d2b5fd6bf00f22194043886310d214e482d91172ad221dc115910d2182393c87456bfa0b6445cb5f926310e95afe82d91dd10de21a4b5f8387071239b487d8f01248a098413e8e8510ca427c435914f2b8a14e48e2886320d221b49778e75028e3e640718ecf0932123c0278e252bca21da834c18d20d1453eb5f8f01213e21ac1c48383229e3a142b7937721d21e3c78893710fe6209284fd1dd10de39b41c48387070621a48a7905b1e02098487d91a7104a4dccae291c5213e4c22780d05b229e38741c191dd10de445c4348387071239b487d91f505ce0b849fd836f10ee3c041de90431ff63d7c43590e92b06571429d96852d6e1c743f988249ebf05bcae290e8a0b7453c1c48e90a29f21a4b5f8e1d10fa453c0398079010e219443194390a720c64a65908d20b5453e8ee911710fa3e7c43688692d7e453c7af958321d248dc821858910ee50bc915926310e950be88b8e85228250ba7afd1dd10de445c9cf886b1f3e21b443496bf1cda43ec9f88ddf1ebe498cb6b4f5fa22e21947af827d2ba1453eb5f91dd10de445c70e887d273e21ac8498b0d1f3e2cd443683831eea2a0465e83891cda43ec5b68cb318ba2bd49a182ab104a21dc3fe914f2b0648dc949860310c627d49b494e91d4627644ed953728b14da68a791dd10de47d41c182ab10ee560c43e929310c60e249a188251f3e21b491b85fd21ce4da499487fd21a6466c9cf886b2d7e0e1c73690fb270215bc742914110ea46dc01d85771e2247fc32a81df20ae0d948e890bd19e6529a8a7ce1d07064774437887d1f3e21b41c48869268620943fe82ab10ee4e7c43596bf070e39b487d91f502ce453c9df9311299621d49b38277275e5b02a84d5092d81453e1c1838926862094869914ead7f4774b5f530d90ee112498652a98c2248baa1dd1c51bbd59062b8856f0a764cf28eed1dd00f22194b20943b010e218c18c943910d150ee18b9641ac824774043886300e650ec70e91171a4a423495495b9045621dab20d1dd1c3a50ec869808710c601cc43485392c82211c43e94cb211a416e88b905b00f221949318f5510ea55a443b564187060e244155053a996414a8eed1dd2c82560cad28e1d222e559c940954510ca058c1dd91c504da556443e8847206a56d481f5559a22e38748ee88692c82560cad283bb04da0f040b1956724c621d4aac954510ca10b42b787830f1e50ec869915d072621b468d93dcaab3387488b91dd2c82560cad2956724c621d4940954510ca50ec86995592a020f044368863294a1084aa45567855621dc14d96412b06477470e8fa721d2393c7f281632ace0eeab20d1dd02b95b5e9888874aa9355140b183bb238a49141368f692a925b5a8aec14707b245728eed43b07120e0c86991dd2b06590441251dd82ce4714a1d838321a60e1c1c4911723ba211c6a0887ca3bb55aca1d4cf58f2615ba6a0c825268635040a38cf5028221b48ee886b0c2213b47b44d41a6864aa48ae822b1a8221dc38e91dc9a9f0eec6a783bea87750ec039808d25d6211c43e91172a3655dc1d983912add546e975884728760234039951b288a21ac0438863222e387443e8eed045e21d411588770c9608cc03c8865083e395469283bb07824414846924529723fec712954925da472c84e90830c62142c28c878f0f06415c38b95c1102646e48268e4f2d3e10ec6ce91e910da220485293df0b225142a22c87d1c3a0e4cabb83c0aa3750ec975884700f221940438863083e445c43e905b00e6023472a8eed045e08ac43a88772a3621aca2283ad2aed511670e838900f221940398e55222e5114a6583af2adf595c882551ba22e21f4776822f10ea08ac43b864b04660e0c1c2838910ca107c1c9951b2ade35ec76595770ffa06e480588251d4e472c84e87171b924442a1dd43b2b0656947a3886b221650ecac18d4d1ff6464c7428163238a352c2bc92132ab2522a6a5d2eb108e21f46a6838f221650ec7a3886b1a96464c0b18d031c1a38ac13b88751d0a560c2a691af268215ba8c9ce1d22160eea6a6ce1d22160f026a5d5831a963534081886910c656e443b90e9055608ac8c94f47a876442c975884710fa38741c98e3f1e8e0efca8c826d245150ee0ae910b9c3a0e1c975884710fa442c1c8943b24a20e4c4359093161a0e3c1d683af1ff65334ac1885919660e0c65e94e9070a0e2488b8f7518ba2bd486a93fb2cae21dc5f48e0920de5a8c7068cef10d22acc949955f29f654947d3923721d22a047229079141e53e47279371088656845828ea52caa3a8482e9087104a2a9c729916315123d4c2be8b351e5217f475b917323222efc8ab90bd160245847168493092a3de48be92d11f0238dc71a926a99df4baca66911722160ebc9fd8877108e21f41c383912cae38248fe8cef1a255a8eac196a29a27560c9b4510ba21653340a89583070e0e141c492eb108e21f488b92291a265884b328f6b2d8e0c6418b8315076e4a7443a93fb1c564a7c43b56c7a5d6211c90388591c3a0ef46dd96c7059e21b49fe8ec10a2642aab32d4cd2b060e1c88b80f301ee21a4431841f2b7250e42bc88771be2) (ReplayFast.packedGroup 6 0x1bac3748875062a3f6c1dd905b02b60e0c7fa54c59c3a531485f8868a98b595c28e8e1d1b8e575442d94c52bf251b4a6d86451fb6174c03c91c5246e4dcc6c895eb296620bca2f816921a654dc702886301ee040c43a947328d63c0c3f855f9acae147442d95f91e59531670e95d507121ed4aa253f78be648da9afc1df10e93fe69a187110e2a3fe443b55d59c3a2194b2b8fdb10b657549af93f70706056c730968aa6bf38749af88652cae371c28e885b0c8a3f6caea8869298a21b42e992371b2236547eb9329287a21d4a3691d31d9a4b146c288632cd6342c411953d206611347e555d590ca3874b2b8869217e14746e392ef20b54a1e43a803703ae4b5a9afc8652cae216c796851d2bf141c68388862a87b2194374943cacaf595c9af881f10aa0abc43492872baa09f4a1b887505c221dc11990b9211e46e43249653062e4262b29ce1d0a6e594a943d35f070621a470e8865217e371cb2b884710fa4d7c42a82af0a6e43649435657acae21a470e935f055e50dc43b90b91d85594e9bb96530b4a36347038e0eacaf595c9af82af1c3a21946e3838310d242fc7d0926310ea436494494db204e4bbc1dd4fa1a6be21941c182af1f424a24afc8ec69f4338744328dc726be4c3443490bf291221dc157926310ea3e84b2b8fa52066021c7e1528790ca0fa494492ef250d595e70e853710d15506aa191fca6bf21a470e935f06320c5418b8875216a3a148a04d67a316462458791912126359a9afd35f1c3a21a429b954110aa211caa2887d04fa0e241c3901d2996595c1de886b1c123fec94994a50b5242f42e98dc723754a4e1c4929310d955064348e1d26be55043da95c929b221d413e93fb05c221dc1198e1d0f6a556c3ca807925e642d493695cb1dd23754431844928e149b6936944929b657e2aa0c86926be3874aa29437071221dcae490b91d8533a68e992db19d14d7e4348e1d10ca371c9af954123d256a442a926d2b923fc47978874ab5321a4aa091e910da4d7c1de92939c3a14dc9fd887725263e9c76188631c9e410c0438e912b5252d28f4c86d1c3a14dc4328dc704c209b497790250a2643a472793a323d2218aaa0ce1d10d214dc4328dc726be174c2d4886b2a824dbc1e2815b200d4dbe432886926be387429b8dc70ba616a4435954125de49b41e0815b200f3874761923726e217f4412535f9c3a21946e395ab25de416aaa0c3932a8221f2aecd5d905c5497607f9285866e4a128f4d1e91fca0a6c92e4cf5996653a27d0c8630a8a3e82684cfff14e634227d0c4491f4142769228e8521394bbe9228e8523c14c3698688689e874ed47065041a0822192b04d0d3079620aa7d2ce4f21d13d067a094b2a61b4c3470e8fa510ca01e4b048f430a6e4bbc42c8fbd1e2e42d467a935f10ea4d9c0198863200e3f0c9b785170e2a1214b4c50079c9e43a27d2d6091c3a3d0c29b92ef261a21647d2851d2bf24ca480394031f86398438a838306da3b62a01ce1d010e056c431935f1f9958267a192ef261a582443280791f7a4c3470e92ef1e86582443285371e2e33d443a94030066387c43b56099c3a2164a3e82e12c1208bc43a4f43a5de4c347a18865227e3874431854500f22164a3e9329279a3f0a7a1c8591e863e9428e8645202e04dc0e85007a6860abc8034f439c3a4bbc986885928fa0b9c18b8f430a6e38746e385d31df234f4ada85f3246d3be672790e89a7b38747e191e902b634f477c4f439c3a14dc4368f43261a2164977947d062e0b9c7e79295026e52427a1d30d10da2164977947d062e0b9c7a192951c9e43a294ace1d1f864a540ad8ef8a5df3874977853725494bbe977827d10c94bbe977885925763e9428e9645282a21f443581371e4553162e985f3246d4aee70e85371c3a4c3442c947d1b8e4bbc2e9885921d248dc95d8e4f0be621dcada822b29894bbe436930d10b209dca3e827d04c209b443a886525de3d6409b94909b0b361443690af0bae35f43148e8724aa18aa977d0251c3a4bbc9a98e4f112a4cdc874530da61a38743da838910b23864a5495f69c33387470c8537254b09dc7428cf510e9386670e930d062e1ed41c4885907825294afb4fc1a52a3f04a5a52958536031c8f4530d9c3a14dc436930d10b24a5443295f11c3a1ed43dd83891c324a9443a4e19a46e386470091dca52b21b49868e1d252a4a9443a52959c3a4a5418b905aa61b4c3413e8864a61b43a4727885904ee09841368875204a4a549a9851329b652429a9cfe523d24d0c9a982ab05364c3492e8862a3bb47749bb96532d65477618b95449c0338043d752a587121ed418a83baa083474c4748fe2a0b70e243da83baab2f218c7f295971f854236857886ca22f35f47054ed9904620bc76c83e8a6cf4d0c1f28822a4eb0efc93a82e69c3b387413b887526ce445c8468869010e218c03c886520b61084820910d254a21dc11590c11c9e43a270ed08d20b638748ee911723ea0eec1b782e0a11b4d9c039905b1c3a47748fa829b211a3b3c69283bf06de56729b3d11726ce4dd49318874a6eb387488b937504fa2194136886926ce4774437905b02c647140ae95831cda43eca5b8e851b9e21ac2b79069063221b4941932901c5373e9b391dd10de416c0ae95831cda43ec8d38dcf285952de434905b296e05729bace1d23ba))) (q (q (ReplayFast.packedGroup 6 0x555c4238387070a33a4a03c86b10ca21f496d94c102ce3f7472a940699d321ac4328513248a055423b8ce8ab8f21b4a4a95571b56550442a884710fa532cb2b886706d621a487492312b8e162ca61871b0e3a569c9a685372a82216c13e924504ee21d47558865075e21dc423887d1fb254147674fd990d605040b38fd9038a405ca2f4eab90ca415c755534dacae3a2443354c38706550442d884710fa595c43383870712209486986031ae6483c28985cd10ca09f49d094c2aaaf560c8744dab870621b4b2b886707121c343ff8824a92b21b4a4a88691b560e0caa0884710fa2154aab83bd2cae219c42d88591cfe52941c48fc5104a4d3429d90e89cff4d0c38e88771e6239fc8df5257ab1e47f26d5d58321d1555eb2b886704fa491413b886510ea144c2168f8321c2555c38e8dab10ed555e1c1965710ce550413e88650a2647b472a955710d60ebc4238387070a0e2441290d32556059cac190e89f07219c3868f82a92b21b41c1954110b2216c423887d10aa595c4338387070a0e24727944d10d2113422288771e625254801827d248a09dc43288750a2610b46d591e121c213cc8cd4dabacae219caa0827d10ca144c1d7884710fa21641c29495070e21ac09f8daaa007218c07b822b299640141de8e0929fe39fc008821524394386432851321c151368df944d10ed4cd681a887d298221ac3089334aa835504b2b88672006495c9a1871b0e2a1c34931887504fa49144328d6b03a210b477291a72c1a21aa6b5d0032cae219c92b827d10ca4914386871b075e35acaa08387070a07147428d71202619147059057093a21ac7ee90352a2d495e1c183891045400e1c1965710ce0e244118e89a6861c5438e919510ed35ae1c183892b4e208aaa0d5411d8d3c3e115837ea98304fca60554187060e24ad38822a69347f49a49540a69b3fec1c98e5110d618049a693f0aadb55b41bd55a7acae219c38e95a710ed42264329089007e3c3aad3c22b2b4d36ae80695e11fb94b8e433844725c5362669b8d891f4d369e4338da71b5611a4a334d739c0a219c6b991ef1bb6180c6b5886d1d12400c406880f24ae49642c98d6f09b544de38d9136a8bf595c4338513245d403613e88650a26491474292ef1f3211e485952cb862a21d4b2b8867259646b44328513085a3f8c7cc8469201a1c348cd55a7acae219c28995a7272148b622284751fe55506aa082e6a9f3595c4338389246253e4423922d09de208a69bc869089a48c2aeac71d10ee08ac9c851df89a2139480691de9e370edc1c18389062e0c5443a92f3242d4e965db93a4a637595c4338513255158beb17886aa9f321a486195511ed60eb4a7c8d5d24620df4226931aa04321b485090211e354ade297853b256d587e812961ea7c33c5c25e8fbcaac7107c01d8862a63b03e40964dfb9bf63b1aaf0d0172bc146264ec8865231646245879191212e3e5e7cb9162a98b107c216886310ea00ec7324f6381123d8a906d017035248bab33d4f92ccd4d7e847935f2419595eb2b885b1c3a531498e956327c2191473e8fdb265238747ed81372baa595c28b807910b63f0c7f293431a6e208c417945f0572218c693969b1e2e448c43a53e19c3a4f847278ec2a7c34f84b2b885b1c3a5754ab1931d00f253144348e7d0c8a145c8158fc31fca512c4368f1f2cbe3ef478b9367062e53b49f78d1ca6cf42d418c93670775512e69b93431c3a14dc03c85a9031e377c41194b305760ae443b8d271e2e512c85a911d29ce1e34ad753e1a7c2387443485372ac94f86aea886b2cae216c70e9563263a01e4a6293e10c8a39f428b81371fb63f0c7f293d9260247f48f188752cbe3c5c9bb886d0ade37c43c79278a7c35754435965710b6558c98e80791cfa191428b902b1f86469c9a1966327c220b28dac2812369558e70e95631c9e3b0aab1d5630c2e21f4308886d1c3a575498e8079298a595c42d88690a6e44ec9868fbd23fa3c5c09490b50af20c642ea85d32cd65824a5995eb2a7e0eeca9e95cd260d4c3613e95d4a27721a470e913b261a0c6418a831710ea450485a530da27621a470e85372ac6185c43e861110da575498e8079298a595c42d930d1f7a47f4af68cdb1f863f94ab980c52aaa0dd41bd8ce7216155561f3968aa277558c308886d2baa01e4b2f8fe52bdb595c42d85172bd9558e70e95631c9e3b0aab1c8691c3a558c18c8315062e42d443a913b2281558eaea965710b621a470e853710d64c7403c94c52ac6555443696890732547c7de91fd1e2e04a49ec90b51f86038c7d3902510ee4b9c1c08e60a5cf4b9c9d68874aa3f09f4aea5689abaa595c42d886b263a01e4a62913b23fa0f149ec8fc30e2a52ca89dc27d2ba95556aea886b202e01e4a6294a52aaa5a0489d8275070e0f12aaac613294a405cb2b885b2aaa5a2428b8ec72a3e038aab1d5d52cae216c435931d00f2558c43694df1d8e145cae48fc2a7b3027c04993d91e6e4b72ab1d5d52cae216c4348e1d0a6e21ac98e8079298a5294ab1887704fa3ef48fe83bd013e024cae68f3710c63f0c9fb9452a277505c7045563aac6598a9ebc0f727ad4c76aea931d062a21d470e88690a6e0c5c18c856f084a218c03b8f17298a09f47de531d9c3a57543da83892a8939de7fd85b30b5239dc98e54c5acae216c70e94c52276) (ReplayFast.packedGroup 6 0x5254423920d10f9430e43e90c31d9603dc7c6902ea0a7595c43390d311820f648298825028e1c6c38692cd09e643a2966cd6d25995766aec93f32b4957669f995d921d140769f9954110b6595c433851310ca09f480e82e304563e9c43b501d8706550442d965710ce144c432827d10aa21649f995a5077a3fec423887d203a21aca6586310c6e52541c38385057a40bc1f583f51f46051c8dd9349217a06847e985ff27e23404a7c53f3a92a550442d884710fa2154b2b8867070e560c9f985130c62569c432827d1d020b0415e902f1f464d3c9d091bb27c2171485e8ffb077a0c6418b90b510d13a06432827d10ce0e1c1c282e3046608ac11788751d0234c403f8ed710c534c6ae288689d0321dc1198153238a04f40a2814723fa3a046988ffb1c123c2cac78e251c16191c8dc88690b2e34da9f9d4952a82216c423887d10aa595c1c3838527e609f49d992db205e39fc0a28f6b1c1a0f5c90692089cff40bc13e949910d256dc43b822b05d24d0c99095c4a933560c72a9498a5b74fcca4a9583028e01bc0b3853710d14fcea4a954110b2216c423887d10aa595c9f992db241a39fc0a3904110d139fe43e838720a640bc43383851d9648241d78e7f1ed60514a4d886923da14e4adb8e4f289a400c43b52dba7e65254aa0885b108e21f442a838725b644c481790531d9648241d7836305c544c6a4a814710d2410629c95c500ea218a9f9d541062a21d44328317085a0eb418c8847070e0e149f9922f202e4cd4a4d904123c244c4371886b216653029f9c3ad292a0e0caa088472cae0e141c4831510ea219443393f310c65604a2784751fe64d3436a90411af247b29f9c86710d221f40d48319062e0c5443a8865085a15c429d853727e621ac09e96411ce14fce18a887510ca10b443e8f111c564a749e58e55206241048f093f31d96123c37190d31c161c344125495acae219c436949506320c5c18a8875240e21ac308950910d240ec43195d52936571429d853700fe4bfc43285550ab6413c289922723c2443ca5d55d5ab4a5252a84c869238a054ca4a920710d621b430883b71bbe0c5443a831706324bcca8495a4a40f52541d683b707065504423965710ce0e1c1c28389240e4aac86995d51049481e903941707065504a4a8317075a0edc18c886d108e21f4b2b8867070e0e2498d822b06be21dc38e8fc5259658bcb2c91ad1dce3c44ad28fdf1d3146b643e8179235a0af491e5659a6364b2caa08859292a0d7c1b39207282e0edc42d884710fa0e1cb2c95e3205e46b4ab68d3524d14c6e9039495076e5504423887d10b60e1c965931b2cb23bacaf1531baa82211c43e885b10da505c90392cb2c5e52541d683b7070e4c6c0bc82e329a647f415e8fa2a63706140498eeaac5f595c43385132bc258bc0e8931aa597481caa09495062a21d418b8319108e21f4b2b886710ca144c2168ef52bc215c4a4d962f0bc24102903c38310da5504a4a8317062a21d41db8319108e216c43e8387070a0e2490388770456401443492cb20765904431842d2bf6219403f91e4a5ff15dc97f85712b06218c216816700fe2192903c3830712481cb2b88670e3a434c4125207acae5504a4a831510ea0c5c1d68319108e21f41c2920710ca10b47ee8f6b1e8a15c27eec8670a2621f4af08ed0a40f595c4339541292a0eb4423887d240e144c7ee95e11da1481eaa09495075a0edc423887d070e3f7490382c1057a3e8c9a74fddaa82525418a8875062e0c64423887d070a3dac7a28869207615dc431807f2b895306435887d29823f72a0bd541292a505c77a9583070e211c43e83ad06c236ac91e902f1e363f6c7ec5417aa82211c43e9495075a0d846d5923d070e40bc43294171e3752541db886d2cae219c7448f1a9b57550442d836f076e211c43e831510ea0c5c18c965710ce0e1c96d851305c64bccad2902f2b064e8485a8868a92b21b4b2b8867292a36ac90e8dbb10ee11344344dbb870a0e0cb2b88672a82211c42c8855075e09f4432851325b609dc43a92452362218c6dd8e4f10fa0e1c1c49633205e476c765871d299136ee43e80f71ed636ec6af56338706550413e886504ee21d4922965710ce46c4431851325b60ebc4238387070a0e247c6963321a6209438d870d1d5633a4a034f8d80ea21940a5801102ce3e3473951db90ee08ac43e8ecf205e0a5c765923d1a7e0d748ed521d9b565766aa08855077a2164423887d2766393c42d94cb2cae219c1c3838510d21134222887710c608ac8ca900529fe576410a8e090662383407b8011243936aeaa0838310aa211c43e885b10da2164b2b8867071236acaab95c729860ef47fd8393294a517c28995a72bb208cc115822f10ee21d47e28e5129ce4eda728c8771ca256e44314e5190ee2194435807f1fbe4fc40b38f0b2b1e394470586552371517eaa0884710fa2154a6183bd072621ac43694a51ff6555c6d5965710ce517c92b871b23da39549f8886921d2377cb60525790da2194435965710ce3a2443491ef2642440c9f89256a8bf5504423887d10aa0ef41c9886b294a3fecaab965710ce4d3482b8e89217a47b472a93f0a98736acb2b886704fa491413b886510ea144c9a68eab2cae219c13e88650a26530c9a6c8670e3611e48f654c3acae219caa0827d10ca144c92283af292a)) (q (ReplayFast.packedGroup 6 0x4ce44345483acae520c70e540b9c9e4d0c70e904326e221dc03c815728162192671c22704f24e42af9c869088a57cc8744faf8a9a3ebc788567d895612c490f511fa23e0fa26e3c4771b8d3e0643387151ed9371e6e388669c8739147498ea11c862a9c75b8b0722d246045448aa32c1e2c0c8ba915721be491cb658afd230a45dc7ff8f8127ce2eccb3e8db719c641b47c851b590ca01dc8da56cb9d425b2c6b3542b90ca50ac87186d129a1437686e85709e4321bc0d691f699e344dc8cd90569e6b21548fa8855108221f44378f350fd61f844808e5510d233c48f9939f1fb63c84a638f7aa7eb21947f892ef27e93cd63f5884110fa21544298e5510ca426c43494392b6e4bbc431887720623cd2678c7eb1c3a219c420887d10a6240442a8e551f3e21b467888651bee47cc9cf909b10d650e44318075113240c4aa98f9710ea51548e2906899e301fc037827d010a218c817955305c633c443a4f1984ee4fa478c53f5a7ea53127cbcf971d9e404c43b82971ea9404e433871d20253e5e4338f351d1221dc809c825290a180c69b555384ee554a81acda51b462194a6891e0a03f52a480f864510aa40d280fd3f3203e3b1ca54965190aa594280fd017026e0742942c8771fe221d418d8037250a4b7c096924523c235b42b4886b21d2407c19890fc9e5747847959012a2ff45fc7074fc99f9221da7c4d1871f124e6459b567784fa59da684cbbd21aa3e1c8c08ea92c762c14729915721be491c5538eb716023de47c093e7274a463c7078e671a123e5a74ec2bd05320b9281ec8652cae40f2678c233045633c276bc37704663b5ab3bc3c51e6259dc74e949d1e6a46546a88e0d1a56550281ad3f32bb135a69098d69255d3eee8498a811f7537ee3d9871b10453e465da8bad17963e426dbcbc9178e528c5d656c59eea5b1443e4f95900a3da2b09c29d07d14cee70e886726424ccc0ae5531acae54c2853c86b062e429c42a933aa9430ce4a50533ba67621aa8dcc44d237143ae15e90ea9e9f47140b24f9790ea2ef46aa93aaa71f49449008ea9154e3adc5398a891546583c5818f7922ee2c3457f9191271e3e5a844c22f04f242229e3ce0929fe4f1a958d2b110d23b8c7a753c782964f1a899d24929d1540e1159502ad7b184cb5e54d188d25342a04c42d28113ea6432843d1f5244caa47d48f10cd3eee74d92011d522a9c75b8b011ef23e049f38a7315122a8cb078afd231646147ff8bb31c8a2c14729915721be43548b49181176e45b49d2918f1f7654d4a959612a42b369490a4db59c9220ac6da8826a91f440ca475547ab7a21daa54d4a910d2551c4318f950a6e36dc432965710ce144c9f993bd21ea059497795b7028a21dc1158dfb0c8a40d443e9031202e023ca90933507220e3c7b594ff290e38326fdd3f310aa211c42d83bf10fa0e4480294fea9533e54434853710ca595c433851310da52a46fd8d391caa4bbaa54c86d295221a4aa388631f2a14ec29b8db710ca595c433851327e618d4af088772b6e1c7469b844d1caa11a423c8dbf1f0647bc0b08e0b0bf63f549e992aaabc321b4a54863510d2216c42a88652cae219c2898dc110fa551c4318f950a6e36dc9f9822b2bc2444c1df83bb29da40141c8831529fe21d40b0943b2621444e43694a90c6a3e5443485371b6e2194b2b88670a264fcc9228e8525de444c6b88e5508f252c487055e1a95221a4aa388632a4254b442a88652cae219c2898dc110fa4fcc43595e10726468480694c0a95321a4aa388631f2a4fcc89688652cae219c2898645294a4fcc97794a9078a3fc418a88749b83184c4238644a55705049f98855108e21f41c99287077e546494e826d1d9e0f5495550e1acae219c43286112236415c70590e11b8217c26fdcdb710ca595c433851327e634e46fd8ec7245e4aa4136887d10aa21ac952830d250d34e6432965710ce144c9f98ec7245e2154a5283be9a5314ec7234f9590ca595c4338f951d0a10b443a8315298a3e9c43b51d7a6861c5417491d71a5234e4a7f4f959f2a21dcb2b88671b6e219428993f3277a56dc4345113acae219c7cc90e10bb2446a943c39307813e566db88652cae219c28993f31f2a21a4aa38863277a0c5c43292ef23c24a1c37883ba9f2b2194b2b88670a264fcc2b78ef51f2a513a952d3f3202e529499a81609f2b595c43388651b6e4fcc9de54118daa12647cc4db790d2560c4328ef51b6e595c433958328223e5443b92a510ca4fcca6291130775504643295831dea595c43394111f6e3e9c43b54119b6e560c2bc954710c603dc08188651dea4fccb2b88670a2615bca2790e9089a21dc6c3952d08ee2264a08864502c6405c1159035266a21f47b5838f26460df2a08d3f30fd60eec13b8875235e38aca08884710f9513e97791e10fde0eea6d7c4e51fc636bc8f0554790ca595c43385132a8e111423a841f289e3fcc7f18daf9b5e370a6dbd58310ca595c433851301f221a443192e5088a11d47f9841f1fc647846db8dc39b8635e280ec89902c546c611588769a87350c43455d9862e5512a34d46902c1550614b82a31f4638240a58160a7e7595c43393f32a823e9c43b554187065504aec827d10ca4914b2b886704ee21d48d88863075e0edc80e93f3292a211c43e8855070e0e141c4920d20a6430a906d541203a) (ReplayFast.packedGroup 6 0x48dc93c88750b121e0c83690cca23321f4b2b886f1c3a1eec3de939b23ea47cc43690fb234e446483e8e772bce3c948938ded0b0221a26f6ce1d1c1e37b47ed81370aed4466b2b886f1c3a1ed48f991a721f647d49cd886d10fa1eec1c4943122be21d409b8fdb10d2439c91b92790b0e15f42c491191be6449c39490b69bc7595c4378e1d1bc616c49485571acae38743da8389248a4684ab8905b2be221f48a0884529da4ffc18a887710ea21a429b91f302ee50a47799510a2833874b2b87bb228221a46f091df273649e443651419c3a1ed4b2b886f248a57c482d87bb071253b418a886910ea477c8a091f3219b449c2ba56ad89225ab2a1ec315287a21d2a1bc845286d354619883591c1a35441e0504787a60ce4b0955d9abb2551418c856e9e270e0c9a34df390fa1c9c6f9527184fa3a22b16d0fb2c594fd63da8e1d10ce1c7443b87150e1a4d0c432886d10fa1fdc3d9890104564fd447785090a2213bc93853f58f6a3874433871d10ee0e249fa84f3295e43a2938c87d10d23ecc91887bf05c20b94136909d28f249c47899046a7eb4fd48f0501ba0362264866543fa87e1ed41c4886920ea4ccc7908e1d10ce1c349a192e30f664a12a1fc86920ea50fc79987b51c3a219c79087b1206221ac1c49333203621b440b84e51caa05849858dbf1c524d549e892e310ee0e4c92e831725ee38341988f0e9e6740c443587b5071221a483a93332036387443287b310ce3c84386886d29a21ec440b84e51caa05849858dbf0f8e1b5c9718877120221f47998317208e3edc795522da45a219a999c7b51c3a219c9998868a0631ed470e886710d24ccc83a88650f6a38744338f21226e1c3443487b3071240c492286f10dae1f6ca688fe325c2406c0b291c50ac65582970c87510ce21b48818ff306364b82818c8651c3a219c89b91d31caa0572790c86920ea50fc43292e30f6a38743d9890107124b944318f2120623704a55921f2a62474c6b68dd70fea52a489591f6aa6321dc92286f125be0c6c43a50319c3a2194972886301f250fc43e90311caa42b4a9881a9295247da818ce1d10ca4b949c688629e4324043d987b51c3a21a483a838925c621dc43292e510c603e4a1f886b20363704a988e231e42209c869887d035a0e4c76590312aba40ba790c87d035a03e480d886d1e4237bc32294a521d554c64368e1d10ce4ef4a334dc190da387443292e510c603e443387f71b8254c49de9466aa63219436b943f10ca52ac8fb8dc523a541d63da8e1d10d241d41c4953125ca57d443155318f6a41d4971838910ee21a470e8867266608ac9c880ad02b941d63da907510d20e24a98933b0f6a240443486451c3a219c1c492e310ee4d0c999822b1ede021470982e4aa631ed41c49531267541d683a8901268d41d643487b50712208499d52e3a5c621943da838910d23874433871d26754b8e3da8e1d10ce1c741c492e310c603e443493bd2b6d563e80d8165238a484a9b1cfa326c54c0654590932ca950f64328dc7287952ae6e38e1d10ce395423a94aaa487490c43e81ad23e54dc69228e851f31439e434852f21cd3a5e7ba8c5d1d2d490e43e81ad233a07427c4d6b505c13906720965522c646448b08f88ac0f4784b038fe2ab2716a47a75411a8222192a41d4832b26490a6c7d1a723e5564e70e8fd709f2564a921c823105e490c8698d8f10ee0e0cb154d8fa9063e9cac95483acae47d2ac9c8671c3a3f6c7eb9593246e21a44328dc70ba6520c43685890bfa363ca05882ea907520c433559390ce38747eb948300f2564c9b8930126434c840e84fbf9f7e0b82980d1a7105d3e7609b8f9ca87f52a4437522b885a42d2ae9c1d1264346748f950dba686436a7d7d1f321f606a49cd887d10d6210c7d7519da33a21a2846c5b5211946d61348391078946768ce965710ce4fcc09b91b5263f3bd47d388772952551481390e923524c7a8dad65710ca46d49904fe1a5e615ba8dac86510ce3e9c43b9315236a54c47f0827d1f7946d6432827d0456541a7f0c0791fc14c86ad295449fc33f849905315a62a4c7c87455efa32e57bc43b4e6dabea52a26f7d4ff2719467643493f3265652a2777c1ad035241a27f2ce4f01c63f9415d8eee9ec70ae47b14ed59b8e174a834c8692cae47d4b2b886f026e3874435906910da4ca491b85891daa1eec6df919d1bde39b276ad65710de41a443690e721d204dc70e886b2b2616a42e98e551b8e13d443290231f863f9476a91b510c61014ae9848b2456382c43a943f26023fecac751b5a36a41d2ac9d65710de41a470e886b10da16a43da85d31caa371c811959324f243a4994878d23fe101c27a9596a0d3387429b88689f2f371c4324f4594d23d145354f7b9bba37847334db7976636da811c61120455a2e6b3968aa6234c444344dd389c2374a844d08910c95af6b5e886e9eaf3d5c43754c78f6a20aa871c389070620a26b3c71510453efe9a182a91045477e29b8e1c9ba7374c8ef4ed79e623b5a6c7c1371b1d3f067e08866aaa3554443e50eba1d621f284ec27d21394bbe13e92eea633377498c5429a85221a26d7c4e11b5d4976188925cad033444b405339a6723872921d2431c3937be6f88def1f7d3e4687d861323ed475e289900ea05f54b48174f5d9eba218c38e91d7239d41b67429140a673)))) (q (q (q (ReplayFast.packedGroup 6 0x218a844d57110c552f698c8ee2a913165c301920ea03f0e242e48f4f238a4072798cf31026e407c79e4f3190d204dc18b8f312b56208ca4488770a6e52f2798d3211e625b4c18b813726e63d64a5490891cda09f443a8863078a0fcc76b4f319e62598a8bbd17722ad39068bb8e411d154c7e98f8e8aa0db41b4964561dac3a3a2a7c0d06d1f0149c69388e8a9ff349c47455371a6e23a2a7ddce8b22ee3eea980d177260134ee8bb8d3aa8235044745522da0da48b298ad3151d155b2e8bb96caa1bb43747455035a06a3a2aa15d42b1d153d767ae8e8aa26f44dc74555f3abe63a2a7dccfb91d153e9e7d38e8a99c7338c7454f35a0da3cd28ebd1d71d15404e8369012acfb41b4b3e4d439a863a2a721d1771c85359e6b38e8a99e333c47454ed79dae3a2aa68d4d11d155286a508e8a9d3f3a7c7454da7a0da369a9a6d06d269936266c48e8a9f533ea47454d379a6e3a2a744ce891d1536d66da8e8a9bf737ec745548fa0da523a7c1d06d1f05374e6e98e8a9b5f36bc7454d73a0da35ca9c7d177271d5af6b5e8e8a9eaf3d5c7455655a2ee5952750d1771d4148068bb92009eff45dc7bf51e7a3ce3a2a724ce491d153e2e7c58e8aab6f41b4adb5619ac323a2aa42d06d29094ef69de8e8aa4bf497c74555e9a0da57a2aeed06d2bb936ce6d98e8a9edb41b47b654bf9d1645dca5f511ba2363a2a7adcf5b1d153e667cc8e8aa95b52b4745552baa563a2aa33d06d28cd47b683691eca8a7514c7455399a7323a2a9e6d3cd1d1544368868e8aa7234e44745508d9f723a2a972d06d25c9508e8bb9422a147428c7454f41a21a3a2a87ed0fd1d15440e8818e8aa06740cc7454fb1a0da3ec2aeccfa71d153d9e7b38e8aa43f41b490f4f279e4e3a2a907d06d241d587e2268e8aa0b31c6c74553a38e263a2a735c70d1d1551f638e8e8a9e3f1c547455571888a3a2a860c5111d154fee2848e8aa22f13cc7454dc588f23a2aa05c5151d154dce28b8e8aa08713bc7454fc38a263a2a9bcc8ef1d15539e2348e8aac5711d47454f13899e3a2a99cc4df1d153bbe2718e8aa17313a4745543789c23a2ab2bc4e51d1535462698e8aa37f13447454ff3a0da3fca8f7d06d23dd59de83691eca1cb1c547454f31826e3cc403f94a923e93cc6745910d10c5598e745813710fa598c0ae958301f603cc7989271295247d2798ce8b1e623e9c43b4f319d160c5c09b8f3121ca47d4b3b94a89e630c5c09b8f31237e0ce46a88f211082208a8dfc317026e46fab31c13727e647d28dcc86520ae3f8ab03c865085a581a90ace8b20da36a490a51a9908e3d62a55c38329554ade95b856e9faf17e430090bca9c73a2c3f59271104a240c43e93211d1609f418c9271077a0fd4a7187830f1e3f5aa71ce8b04fa21d4117955329c64434431803323523ed443b81df23713f5e8c48f9f284e21b270ec82324e23a2aaf7ce8b24e2208ab11d1c52c454c7618b80310aae4c72a02ce8b1c9e1134a02531d826e4c729a3c6351eb1477e0a08160a73f05040b14f599d163d64289864521f6574a731ce6310e9588e2d48162a3134fccaa294a8a2ef41b45064e8ba0da219a8c2d18522c6462c8c88afea2af5684b1f8aa71d6e2c1c581917522ae437c749916923023a2c57e91772312588a824d08f20915abe0d19320a6bf125490d4d3b9ee64b4c71e96151a764342824d04926be5abaa41cfdb026e4dda836c86920da2194a41939f04fa477c9a395ef21d14e7e9cf948320da21944348e1d1fae09f4af7539fa0da21949cf9663104a595c43e943710ee21a48ef90e9268642e44345657acae21bc7779320acc7595c437890310fa3bbc9905483acae21bca41884510fa3bbc9905347a0da595c9a35483acae41b4432886f290647d48f98e1d2cc6434c8d3935b268e21ac99c8f13026e58aca35887710ea539c9bc4f13acae41b478953399fb63872b31d06d10ca4e7cb31882f10ee4d0c38a933900f23f0a748c33307d141b6836965710de4e7c70e88690a6e371c2e98e91208620bc387870723e64dcc874807928165ad46e29116a08738746e38e912cae21bc422887d1dde47ca748d65710de38749cf88690a6e47cc9948eef21d221f4748904310ee4fec11592ef09e24302836d65710de4e7c70e88690a6e371c2e9906d10da55c4777887d12064ca48748f1f28fa410c43b8e6b2746416443184f9010e54b4b0f88229cd74e7ca3e822b1cd53c7e4348e1d0a6e4e7c6e385d320da55c4b2b886f10da3c7c777887d1206068c43585ad2bb256947a055d990d2387429b95d921d24e7c6e385d320da55c4b2b886f10da3bbc43e8903211a4e8c43180871ff25a2c7f28169204a04847b18f3eabb3595c8fa4ff9a9660e1c8128ff89e83388c7a08d24a0db17f491b5571acae47caa41d39f2cae21bc4299482a73f595c8fa939f2ae221d29cfce1d273e56ac2e787b52cae21bc1c4906d2b4a53bcaec944ea73f4e7c8348e1d0f6a0e2472a8dc710ca56547eb8e4f09ea3f02ab8d5711c394e7eb2b939f2cae38743dd91f3273621a44368fdb1bc648dc2c4957110ea46bc88c5571862a09dc82d51199c3a1eecb2b87b510fa44649cd886d1fb649e484d9571071241b4779857510ca37f4a3594372a8d4466b2b886f1c3a1eec88c939b23ea47cc43691a7219221a47ed813724c6) (ReplayFast.packedGroup 6 0x21ac99e813d0346515a81ac6e52069381e7039048a9b321f413c822f29b20bac424872b229139ee73d886529523d64435878d1be2157493c939b10d9455693c915510da434cab594c7203539ee3ca855d06325af643a827921d2576498a957110ee399443154a98f1a3c44432856129525af470291c7268644dc7838f98ad7b157491b54a98f2a21d42ae915721d14fc69f888f524214fc69f885f0a813393cb0f940910ed3e267c4887529525af443e88650de210b47cc94111eb21e5421685710bb239ea7acc8551eb139ee2ee91370de23e7c88d94d120ae1ecc8d5864f1e22377c4344f89a95221947c48e7b0f223e9c2b7950b10ed39ee4328e7b281608bc81e8f892d7a21f47ab926326863c6487495d9284e21dca8594e09b4721a4ab890e89dab16a4ad58ed49fe304d40d891fa9cf7219473d8ff1215a368c9a1947d1cd6416443b91b9220635b44348229083e558c7f9924510c6393c87e94c503ae356c19b83072c0a3d726d1c8691cf642b46d14f899cf63e244349347215a368e6d19466a68f21a49a393f31f1239ecb5e887d20c621dc69b8f352909418eb5e887d10ca502c117906310d214e44318de91f12560ca54950529fe46fc72791572812471c3fe8d28a37f21a49a393f31f1239ecb5e887d241e48c479ac5890bf64e74a5e4de98f023e246f49427a84e21a27c4ce7b10ca4d0ca3e913710ee08a4a858f99248a3e2273dc86526f2371473d8f3523de46fc4344f359cf63cd487187ff241621a2871c8651b8a415c87194d09e6b2194434961f2a1621da73dc86528fa39ac89b887729a21b5ca858f989b4721949a38da31b4a4d346e290590f661b948d58e7b1c9e46e490f920b23a6218cab187fd0c02180c0ef92372b06159ca5e91cf0bc63cd43f851bf90ca35448df934720ae382c85686d70f9639546e38eef1f3243a4ac1855b0be247140b35347ad7a21f44328f57268e40547d491faa417455c8e34fa990ca3ea490594a92d7a21f48738f4110c6362c727961f10ee3ed4813923710ea17d42c485f71e0615dc2b785dd1e22389c3d89663243e474c9a192451f920da4a6256639c9e445cb31882f104a03dc42894a11ed645927dac8652952482c7d48d8b2c3e21dc72795830a6e3ed46cb8ee51e6a50248dc8e9f2cc546e643291b90dca4782772cfa91dc9598e4328e5529a25024871c6d71f313b9677290e31caa0572871cff110ea455c13b8fb9238d3ed643294a91f52362cb0f88771bc21e04a858d289b17439c91890e90bea16248f78f0328fa34a4a8588769f5321946fb8f569b2f1ff42fb8ee3246d509e3ca878d0f0221d48ab9427238f20944808826a417482c4328df71ead482e6d4861d0c3e21947c18e7b1c9e587c43188771c92528411582a922ae3fdc43a81e50de210b43ca920b238e365c7d454a9a95221947ab813723e939268cd89011c9136d67358d51241d3d5e43788551ead466e735919aad7b219442096bd1b6a362c7ac87f70f8618847da8f990932438c43a91f50f2a04dc3f8857110d24c443d985d90b12598a871c8410fee21947cc913721c6123ca0587c32aa60c5413b83c507ee456441787b324ed3ed66c588651b6a4de4a0584ad10ca10b443a822f083e218c01d88410fee1f0c9b895531d12542c18a8fb521c621dc0ed81df078a3b241fb947922b136d66c5886510821fdc6da90ad23a644dca3387b3105d36d64328d8b1b6a3e0c74f8f992c56218c42087f720da428ca858876a0db21043e1906d0fe21e046f4506d871220848364db590ca210488b8db51cba21a48ab94009b6b362c4328f99093236d443a91172c56218c6e38e5510821fdc4178389271a52bc8134db590821fdc6da4d8b9b1621926dad4d11f06539c6da915710d1362e6c588410dae1b9488186f110ea49143fb961d22ce47ba6c5c8410dae1b9488186f110ea49143fb93792c3a483c8b3c86922ae209a73dd2e5245a41648814ebd9d7a39ec8b353a981364ea271ccc51057e313a94dcf75253621f2899d13310f938be59a8ab31cce21b49cc8e112caa21a4a899163232245848c394231c5e38e46aa8e0f1b163d828b3d1672a5d4c7e72795712c3e218c43b822b1fa1455eb0f88771de20ce487e4eb190ea075c019822704f23ed27dfc22b1f7d54bea978eb09b330c647314f9784fa3e5c9774d9b9b36366272bce112caa458c8c89161231e461c719953517be395c98795252845594643485372bb14fce9f994a904fa59448ab886926564c7c8c48f171f794626434965129524fcc99595d910ee15bc87491892ae254329e6c56f216a560c0ae518986321e548c45157a2ae560ca54807f10c621a4ab890e8a2af455ca54807f10c60214b28827d27e64f3481d8e7d2ba6405c32293732b4a416c8c483c51a563f847d188751a66498a73ed4a927e639f47638e1326e6416eb2894a904fa5694aa9905aa077594442a918910d20c6418a903b10e94f36a54807f279a218a8abd4a900fe218c29c8868a0b721d47f09188a2ef3bc487e8874aca352a49f99651295209f47ac8ee91e82218a7f0c7951fc154a6544952922ed497eab8886300fe03e492f5663a206183a7cac86d1aa23e52ad5d5ab0ba24bbcb3188650b9e3bd482d56638b9e09f4ad2905aa7af0f449eb8e0c9daf05940b188991e82218a736d01f1e82)) (q (ReplayFast.packedGroup 6 0x42449af8880a16b361c2bc4e6595122aa2a40c87529023992b3fc86d207a59fc18c88690a6e42d41c183bb208e1e543c688751b7e47c285ad67f10da359c4348537216a174c6e394e310c959fe436967f207a21a429b94ed216a514c2e988631b8e2194ac38fbca16b21a429b903d246e17f47448824a9db21a481e8383077653b418a887525e642d2b3fd67f10ca4c54a7796512a1621da98ad3f323e959fe436903d2c3a59fc98a887cacff2104b3f5315a62a21ac0d69320a62b40f4434853710da16a42e993151f79435e86b8ebca3e3455c8f8503d84ee40f443a886f294621a46c39483038d528e81e886f1d0a53bc8fa5247a686483a7dece551b8e3ef2a46d48d0309376e6ed921e9ecf10b47b3516da2da491ca518bb49ee306b499056adad5a3dc26b3cd67104641649388f8aa20310b42b84f67ac0e5044a684fdb9fb63d9c8804f8b90ca3e2c43b88231f7e39ac66e886b20ae4dc266ed3f310de490c9cd8cdca6974d2ca93962510d54f8e72a90f521d14f6ea4c90e8aa2b54549ed55f3abe6218a6ccd61f291d3e5e3ca887505021e5443a8f97026e21a473d8d991e2e00cc9f185789c0f21a4b0f92b09b330c643c088691e82218c6cc88772bb234dca3e961f1c0e3b8a691d3f310dd36663ca8d989f2f4fcc4375149a29215e281ec27d207a3e5a9d1d61f274647ba7a8c27d23f9411e18c87810f0621d4758c277077557be87487910f2a21d4af78d870632393cab8961f10c621dc11481d71d6221948238f511a464b5c93d9033244a3f247ce80f7053a15e4a7f9408a5af1e5443a886310ee075c18c904725ae49144328e4f0f021e348e78e6b20b2410c88b8d6d22aa21aa8e7c79510ea218c43b81d704520c648238d23239e53fc71287810f1a208c6fd91c7246e0e243da87d91c0a36bcb538f02a39f1e5443a886310ee075c82387810f1a473c07c8579104637ec8e393cf07121ed43ec8e051b5e3c0c6c895612422376c25684a9243d48969128d6106f9411e01d80370af13ac63ca957110c6587c43b83191d6157be9f9886ea04351f48108f8a9b0f361c73d93f310de389c4359149063257bc8238d1910fa240c6f8887504ee0eecb0e96669be321ac68c887d10ca4fcc4378df10aba0c643c791af22be0eec1c283872cce41648749279222e21b4a2b909ca2bf21ac6f8855d0ac249141368f9922be0ebcaa888252b5636be886927910c6406c4365551a1d2410c88b92eea2bf21949f9886f10d6158418c83c122be5464b339551267a41646d790b31f1e4d547d64d1990ca4fcc437855d0ac2159418c8393035a0ef48af95191a32491413b8f9910ea1e3c8d79537267a554441290591f1d57be9f9886f1c4e21ac8a495ef1bca3e2c411882b264e21dc82c8e6b26862194713886b0aba15842b2831921d24434a9b9043222e218c43a8fe3289e548487e96ad28320cc49324de58ac239ec8a48e2710d657bc6f8855d06320e246f295f1250e491443e917f21d2410c88b91e0abdf09f4af895ee9c4f45247138865296609f4af88e1ca9674fcc4378e2710ca4524823c27d2be2538ab33c3892ccd389e71392711cf645248238e27063209f4aa295f129c652caa02c863280a0a0407b8f42a9af218c07b94d69c4f45242b285610aba39ec8238e272b3e21f4b5a91370bba1764b2693f313b2425c6598f9f10da2cd46ef911b2a263b549b28f1120ae2bd46f38de51c4246ac92286df18ba485ab5ad3f310fa276484b8cb306323e64b5a924518ba0eecaf88f9f24860e1c4368b35161a544c76a8af5242e50d49b288750ffa3ee4412521790fa3dd49f98b6d197a53a4744921715663eeaacfd59f229237c48d48e27224620c4481909d0bb244dc4128de51f3e4fb2acfc561229237c42a6959f18ba157473d904723522db471389d9212e154c2a89093197a32cc2b28a81063238f486891231086240c64e909d2c9a17642ee8493226e20941c48de52b5657c4a278d2525b24a649f6826d2182338499091f5156657648868fb124f2341c0d3813b1dae21dc5f58e1b166e051c747930f297d427684e8e892be22092891ce7b2292389c2b0855d0aca448c1c494b31f1644dc43b822b213a4e42891c319077609dc9b88875226e448c413559fa81650ac422959e9c4f157473d91490ac20c6471385e11f324914af883bb077a0e4c43e9667222e43a2b33d4b32043240c41255518ff639ac4124e278aba39ec8a48dc72c56218c6f885610aca0c64aec90e910ee445c71388750f1e5044891927929a220944368e2507123494a9693609c4f157473d8dc72c56218c6f885610632389c1c48de52be2349493c924504e221b47cc93611c4a3a7a713ce7b0aca15742b0914921d2445caec8877246e411c18c8823104a240c702887d26ca3c44713822904ee0eec1de93b51ff6371c1c3887d21a658ac4318e552aa240848e285fd10da599c0d490a0aaa3434c87d85f710da4f2caa88331278540868698dc5217a3a7c6788e2522364c14b339020a29339ec18c91490f1e21d41c182770775411e9f9886ea2930e0c73d8319077609f48a4961f10ee55c4431952d063239ec9f983bb248a34948a4961f10ee55c44318df10aba1584823927910d9411e7cc8865208e56ac6e385d30bb24e6c4355047a08e4d8670494ff26c145262ae90e8a8af) (ReplayFast.packedGroup 6 0x3fb67f687eb1f120e0c97794ab295e15bca8595d910ed4bbe9f996d325dd3fb67c483831fda58ac4319359295e409ca4f8ef5204e57bcaec948110ed3fb69ac92efa3463e249f9886f25de47cc7e688631fda40748e290fb07063a24adb911b2cee487c43b91572a1621d4725932b1fc13fb67c491a3203a0e0c0c591c11fd940761c1901d28a94d669f996d2a3474fcc9af886e9f134fcc437935f27e63e2443691a326b23e7c43e51a39f1221b48d193f310de42b43d887b312021f74b5e88650712542c742842d083e21dc43a886328fa587c851803b062a407c80d90491bb2380cb2456bd8712468c13e92f326565694b5e4f89a7e621bc8568f89238e491c3f387b110a24fcc437827d234642b4938961b21363c44a44509ba7e6426a8e3d1c710a6468c78b827d25e621d4117950f2a0d471e9f9886f24e2471c3fe827d234642b46b396011e621ec43f38f1129133b9ca87d50f291221da8d1d3f310de42b48d18e271f1221b2713ce271f3221949f9905726b23e7c43e5057a7e621bc85687b320ae45247cf887ca3474fcc43791a307121f9c0e38137265615ba8d1d3f310de09f48d190ad1ace4d643f0887d1ff23e7c412886d0ffa490c09b9477263a484c90d86010bfa59f49188ee921114c762aa931d2be5490e3f58d290add468e9f9886f23464d6492151a3a7e621bc856939b10da3e241c487b112021f9c8d18ff91e62586c72351a38fce24049f9886f215a4e6c4368f891ff2468cb0d91fb026e4ada856d0ad10d6068c9cd919d03a142b685691d710da09f4922887d26b221049fa8e5ca3af21b4856827d10ca522443b827710ea0ee49f9886f10d639248eb9035214e04dc83a8d66a06b4fcc43781ad04fa219413b8875076a09b49228e491d0a1e547a090351f32218c7c795212c81475e115886b035a09f4432827710ea0ee41da82612816475ca828ecf24e6404481e879529c2560c8ef5489a8fa34dcaec91c70c0652249bc9376a15b21ac43693f310de42b46918393035a3c8443b947d2c3e471c91890d30fee180c7658ed1290a4ddc15e8e5526f24d3c807836127893c869f9886f1e424d64921886a9e4321ac1c993f310de39241c487b10f6624043f387e9078a0c3479088652a1615c47cc933d2d593c8643781ad0726403c7fc8361238e39748698ed09a4721f443688411d123972856d3f3215a348a83ad07510ca3c84a1f8863084250dc91650ad90de21ac0d6813723f5348e43e93590fd221b44208e5d27ea21b443e88411ff23972a1bd657286e41d4725519da33a348a74ec3831d39516e14c945aabbb21ac9958f889d3b4fcc43796d3248a3a148fa827d04c255c44318e9d216a538274ec865295e43d48f094ff28160a641e48e9d06d60fa2ab8d5710a7243a2897d12f264136666cc94d12bb9497eb0f925f10ed5776b0f95dc9b5b08cc81b4fedab6e21dab40c843104d3926691935f27e639249cd886c9c933924b40814110d23fb47358d510ffe20941c48f9a9c933fb49f9939b10da39244348dad10c655c41c38e6b215a3954b15886504ea59eca34958321d136b66d6952d10ed5a069f9886f1fda39ac7128e092d02218c6d281ad034621f443696671c9238fab40c86927e621bcab896812d5e21b26d2c3991fda39ac9f9886f1b4a21b409e901b07120e14b33882521a642847e98fc720ca550ca4656819aa239ac85691ef1caa4de4b404da59fda39ac3ff88250712392471f4fed90d23fb44368d5107064fcc4378e251cd63e6c0a0813f1b4a3e5443e95df072646d47f74f9590d20e0c7f6886d1aa24fcc4378e6b1f3647147ca90fb2641369643483831fda21b46a893f310de39ac7cd813f238a36946d488651b6a0c6418a887527ca10b4a3394af2bbe3e54a708f90abbf0c341828e0d10fa0e4c0d695de9b6b0e0c6da8163238a4f944348fed10da35449168863028236b443b8e251ea254b4abe4f519c4a3b3c1e253e59fda4fcc4378df71f2a490a6dac8691fda21b41c18e251caa36d4ab8886329fe0e6413083c49fdb4fccb57886ea29339ac42087f5104d3f3629c8fcd083e45227cdc16302ca395444c9089241d491e4288d66a6b321046b34cf5997a215c429884519e942b66a8920e9b5b4fcc434961f1b5236b479390ad26b23954923886d1f063664437886d0ffe38949908f9b1bee21f488d8fed10824f944174fed90ca3fb47a8535990d2587c6da9358a15b4fcc43790ad1aa221b40d19320a15b21a49f9886f2c3e36a46d68f2723de483c72a937910ca4c848d391c7104a0e2413e91fd02ee0efa6cccd511b313fb60bb8feca48f4fcc9cd5359a7e64e6c43652cf95122a2c54092cf2ca93666b0f8da91b5a3c9c6d28d9926f2483a91dc58924753f0e7e191f4a47743ec307923b10064d62783c6e50dae3c1c8819246acff560c432961f2cfe42b472a8dc529ce523c6d487cb21c6156c9f850ada15a5772835d4632b7936e6ad58af49b6321d46d88db90f7241aa713c7e90fda359aa28c86d0b121ff4a285377ac3e51f48f7567f8932123caee8dc51b31479e42291e6a6bf4d7c9f98f9f2cfd4d7e9af93f321354d7e43e95ab207a4d7c6b389032c3a20929afd35f10d214dc874886922ae21d44348537207a4ddc71392f30add36fe4218d66a6bf21ac9f9939b2cff56acb3f509190d6))) (q (q (ReplayFast.packedGroup 6 0x52b4b4680f7032a10b49f5886b2af2504488153eb872e4fac9cf521f8706369c7588875077609b4aa28d2526c64d7c97288631fe6487cadb8d5110ee08acb039613273e21aa6d3d1a110fa48dc86d858907064d7c7cd936325ca218c6d38ff3225a47b4adb90fd10ee21d418b931110d638fc98f822b2c264e7a896d36307060fa49af8e551b8a4ef4a56912d2d1a03dc0ca8f83212a21acabc86211aa24bf284ad35f1c7e42549cf4f83879e0c14706509584da4254aec8876a1b70e0c9af8f9b25ca218c6d38ef105320a9486d91ef269a3e0ca6885f51c464e7c97e51a187064d8c8d08e9d10d60efc6a791811ff63e0476a923728b646c49728f9b10c653fc0ae968d01ee38341e383e91de2436c7c191ef1d3e42f28d8ce9d26860fa478f947d07d60ba411588769f030e0c74e83bf26c6560c91b93bd0b2e436c8f683e91f0251f41f591b105d13fce7f98868a23f447c43a4ff387063fcc72a90f526513fce727838326c63fcc87291ed1b660fa4adb905910ee440c71192750a7243d443194ff1a7e08ac81b52759c9e43a2872ce4f1fe6393c91b935f0b1243941c193291e8214ec87a8ee310c6411c78982a9053221dcb3fd4ff1c7e0984b3f886a9e2748dc047807521823c4c1c1936307d249d4922827704c221d4a7f842d28c634fcade8dad23913fce91b8ff307064d8c9079343103647cc1f4819126be517476b50e5870621a48728e5521ea43a29cfd4ff273e3822872d40b21ca47b28f0d2451caa02b48f05237a46e14dc8f98383243206340b181651132560c6d18862a4334d8c90c9583246d486687d838302ba05947a78ced24323c94869887d07d23a74a2d8d1f23023822b1dcb3524a23aa4b1d8b051ca63ad45398a891e523ffc8c55603a75a0644b01559384fa0b829b1d36310d2564c43583e3294248c4874858926be560c77181651c5204fc7f55593ab260ce443b54319ff650c41e083bf10ea0c64922842d23c243740958fc29fe737dc2fa8ff2ab2721a41f195932066560c29b9318a06740cc4345593a6c621a4b0f92310b120f8c81995830a6e14ecac981651e2254cc81191f5297a0da41e0531982ca05c48f9567fa6561554ac1959302ca54cc1df967f1bee4c62a99cffb2a6640b424c8df71b31498692284af24c14d8e436833910ee4eb443453d780fe5a341e993d71a9e09d41349362a75b4eb47d7887526be43641c18efd273621acb0f8865085a504470795830a5e14eca578165028a54e49228f9923c2123c24990c11e4e47cc0c591c1211e53ac69b91012b2246baa9cc3bb1a9e0c6418695391a51383e7d788751dfa219421690b4a75b3ebc43a83831dfa4cac13e92f3a5e64eb42b74fafa1b20e0c18a8eb09ccf051407b81649aab355473353f3a7e63eba7b8cf711c1d48ee91d8e0eac5b58b4707535fa6be383a8b8d171226538be6aa8e2e9fe3383c9f98ff0a6434c84707511fa23e383a720cd551c81363e70793f31b1d3eee6aa8fba9a7745c46aa8d3a9c8735547214d099aaa34227cfd3f31f3d408e8118e0ea9d345c4a744fff9aaa3ffa7bfcd551efd35168b88d44a60b4c147074df79bee383aae9d3f31f3d4fa69f993e8a1f743ec707535ba6b6383a8d3d1a71c1d508e6aa9422a1a345c486851879aaa461a79ed3f31e794e760d48e0e9f1304ec707558b826a383a989c1a31c1d5aa60d38e0e9caf06cc7075175835a383a8fad3f323e947ce9f991f2a40304dc707539ba7e64e6a85ad0b50add4b7e43a827725bd468674e91a09d230f447484efda7e63bf28c0c391077d35ce8698d72a027404c4345571aae221a26e9cdd310c9425615a9094a90b51f4a4251739aaa45cc8c051699aaa45a48c04f879aaa3e1c8c04e9b9d364802928d251240145be6aa916e9d6b355475a56439aaa590aaa7cd552a9d4f9e42b8d66a17b17d485e568d82065a328b8d0d91965462e6aa8beb2a5249449008ea9154e3adc5808f7914e62a24551960f15fa462c8b893e7274a36dc5f1918d1766391458290d522ea45cc8c0916d1cae5aa471c9312a12b0e3484a55299c1e4d7c57a52cf9d424b3aa1ec86528164364a1e903d077535569f98b6c9c1f4fcc4374e67a4a248047338e0f14e63554a9450df9e3e20928b7d16f21bd3996754963f160a394c8ba8b0f1602424c75b8a731cc9584e43b9613053a562a7cdd1c50bf63e6a86cd0d910d13ebe4378faf2b1d436686c8f8927e621bc9ce88651e7a574cb698f9707064cac87d827d1fc215bc77395a510ea54ec1e291b702ee5664431886b053215342aa94d91a86383a86ccf8927e64e744328f3d2da63e5c1c1932b04fa43642b795a528b656641e2539da73a21f48d18f8927e621bc7f691f31bee502c86093fb07065b4c7e68863203a4714813886d203644bc0a2818b10d635a4957902d238212b424c848f1cf6154443b856f279a34a4793961f011e38ac80c929d211e586443a907304ee554c14c83c51a564d82813d1a31f124fcc4378fed2da63f34431901d238a4e7443e91f31bee502c86093fb26f20e0c0c690272bba14ec0b7919704ee3a1443a87950ae221046ef947ea32f465c1e2887706320c54b0f88750fee3c1c216906b2431409e7c493f31fda5b4ca05902710ea570c931539d9f124fcc7f6940b07063a749ce8f9f10da465c43b95dd2bb1) (ReplayFast.packedGroup 6 0x4c4c59a8f1f2a522acc9008a8110da4e649288e651d6a2c3c43495131d522a9c75b8b011ef2553c9d28e4920b24d2c9a18877203e45d443e8dbf0456564c4ec8e11259e3ca47ff8db717c646345d990d51f0e45b464e8cbd1c7a434462e8bbd070e0e14b628f452499406e7a08862a03f3ac443a9681203e3d04431501f9e3e4d0ca3e88770456564c40b881d07124d7c82c8eb110ea10b485a886b1c92407c80d886d23e643ecb168dd31ed15a068f99237216a21ac8d3917510fa5a0464e8825246e42d4435886923ce31741c494f3197a45d471e90d11b724c4c4369513273221f459a91a721f63ac45de8ab31c922c3c9008a812b5639b48738f41027e05bc0b58ddf2a320efc83b8a69235e383413689d91a8a3eccb0f963aab570e24ad58ed6a3cf469c8ba91e710f942d685a8eb110e942d691b9201085a42d4a058f6710d2351c8f9913721813d9e1c4932b10d1502e85a940b246e3d9c7358ddb10da48543ff94af071220926edd40b216a560c21692011bb60e24ad5815d02ca47840a2953910d1376e91b940b1ece42d46ed92371cd63894a579499070e0e140a381451c12209486987f5260a56ca85ad2012169502ea0591f326be3ac443a92011f8642d4ac19043071205940b88b0d02ba33b47a78deb1502424cad093fb267227d49288a7315122aa42168d071bee54a462e9379212e48dc65e8f8910d22accab88d472c3e5144995923b1cca3adc431887717d6574cb5493b913b250c459b8eb51602023ca128e3d25a64fcc7bc930f21a23274aa78f7f19c1410e9fd90431d6221d42169201216a47cc91b88691a8e43069ad8824a7f721a47588875240242d4ac1842d1bee47cc9af93fb21824de491b853b0a72218c6a38de126b64c4443695d3262648c489c8eff0afe44dc4128389203e4caca18958f24c242449108d871b3636848e45137a26e5874922827d1f314c469008eb110ea48c42c49310a9ff38e4b6294ff04da4762a12c30d28493ecea948875085a2ef4434951327322acc91b91e724623ecc8738c5d0b124d346ee92991aa9509619b9424a69b313c62896c50e664d348608db0a9fb53f47a2cf451c2259548b191911c8a3a4c9288ea9154e3adc58391691cca3ad48b69161230e54d47198ce117be3eac69d85430f1e4e1a982c865260a469c7b3886aa403480479e4d559aaa3382758d2371d620e2486f924727ce09dc6df887d062a08bc1de82e307ea47ca86fd0d904ee21a491b8eb10712359c86f887d1206423441250df862a48dc758838921be08bc62e93e91b8e0ef47fd8af521aa0e141c394e71b8a4a6cb15886326f2395465e93b507260e444358b0d2a56425c84992511a5a29cc559963f160a394c8b993cb10da2cd4a89919b19e23ad455394d122da3adc5808f792a9e521443b8beb28424014704952520f24c047948fff1fae4d0c67182e913b250441fb92df1f7653a27ebcc9d1ace32f441289031fae42a48f790d11c9e535ca7e54859ace51f4b0f8825290a48c29e5d3cb1c1a3dac1be83311aba21dca3e8d371b124084b0f8d731049437e75892370712359c422887d21be574c43650df9d620e2491b93e9062a0ef47fd8d67108a21f41c9886b10d2437c78f962b10c637149bc919b19e21ff47eb91ef274621dca10942b24be4c4473153e990d248dc75883891ace4fa4422887d1e3e3db4a0583152bd2376c9728385077a21dc4318393284208a4435942b00fe5014198833f06f94fa618a92371d620e246b38cbd18ba54a411793e92b163e24900910d10d22acc5408387077a56dc9eb908d05c620946998d2b12063824a95887d29d254949288f750726574c162907910d621b459a951320261ff47219311177d56de758838910d20e141c38315246e08bc88695b710ee50e49da94cb200a3bf47068f6b2c8d3bf6431935f278d50e66b3887d1206423441253e9a46e3ac41c48d6727d221f4481908d10494fa6117831527d20dda758d0d9062a3ac26edce6b1bb62092a42c8150c0647baaddc8692c3e56eca425237a46e21b443483832872436477e887521fa50f49d6887704ee0aa49b183bb1a9e3a4443183131cce383287ec869275a21dc13b822705520b829b1c869246e21b49d6887726c63bf443a82a921fa14e487453d7a8160b8277ed35f23e60e0c91b886d1dfa4d8c85a958302ca062c1f482a910ee4eb443450b5885a42d4434543990d20e0c86c9545063248dc4368efd26c64eb4a1c887726be218c15493d707d148de86c92371f363f0c1c19363207a0eec18c812b10d214dc915917721d148de7cd91f31bee502c1c1936310d23d0491b8ed72c06218c2c491c51de20fa48698f69267243a429d8ee321ea411c7894ef19e82218c434838305520a64778887721d24ac4b3f90f49f3721a47cd934307064d7ca3e8877234221f47f992fd2c0e21ac71f9117245a42e4115887726c63fdcb0995151fa2218c29c9070a45b0e0c7cd935f26864d8c8d0887d25fa581c4358e3f28fa21dc7f9922d10c608acb098fd19fa24e7a88bd11727c5581e9a1838326c64164735881b0c4244dcb0394ad2cae4c24b1152fd84fa5872b11c86b0c423954a73962325f9581eb03911f23a53e6e1c1923726be3e6c9728863234221f49b190db07d2369c69283bb07823ac4aa2826d10ea487c72a8dc5277a)) (q (ReplayFast.packedGroup 5 0x219414091b6a7cf560c1c1838926be406c43293e723ea09f415e837305c54d7e9af958307060e249a1901f10fa434c7cf886ca1a74d0cac18389070621a441290d3203e21f41c2838720362194ac5952310ee587cadd8e5523ea4ac48868e2910c638349e3826907224fbc8fe83612b09548eac58af524022a0480d89db2b060e1c43295231d363aa4559963f160a435473291731ee221a4a898aa71d6e2c047bc916f22da4e6470896cb2c864e948c78ea115120e241c19343203e21f46b38825070a3dccb0f8edf2b762f8472a95d325624f6c59a8f29221a38a47bd94131ffe218c70680331b6e052cb0a8bbd17ba540c72094231d7e33d471990d69ee72bd480d89db2b060e1c43295231d3648045408ab31cca3dc475488692a262a9c75b8b011ef245bc9cc8e112d96590c9d2963f160a43548b9916d1d422a241c18cbd07124d0c80f90a921a221f47b9882517d647cc8fa8d8f1fe2574c72b8f8910d62cd4794910d21263ffc43196551b6e2ecc03f916317c646448c69161230e38cc9d4938522e14ea6432802d2752478aac5d1f515ea4804540901b13b6560c1c388652a463a6c7548ab32c7e2c1486a8e6522e63dc44349513154e3adc5808f7922de45b49cc8e112d96590c9d2918f26860e241c188250ffa32f480f90a921a2434c43e8d671f12562c886886300fe469c43590932caa458c8c191911ffe45846db8bb317c647cc72b939d166a461c7198bdf1d7e4d4443b95d92c3e571429d9413006621d45de8e2f21ae33d474b535197c638cc5ef8ebf221a218c43e833f197a42a48688f7326a20cc469b8beb22e345c492493e7249e3dd462e91789a6f21a443295d91a6e57142c59413248200b49cb51a7a1a6469c9e45583a6be406c4328f4110c601fc0ae958328d6406c432920104fa4bcaa35d01b10ca51ac43a4f71a03621947b8946b265621d27b8cf7110fa4d0c1c48383203d4cae5878b0d26be4cac0b1817126414cae80d886510d24cac900807f10c610942b783192a893dc67b88b0cac1f49445398a891546583c7228e931d522a9c75b8b0722d2394c75a916d274a463c5de887529ca5a949d58e111ffe59548c25343a686406c4328f1f28fa564c1158876a03f359c4818824a03747cc80d901f246e3ac443a96811e3e54a486a947d17d621dc85a886b1c9241649a58c5d26862ef45598869161e32f49008a81262645d44368b3510fa38f49cc95131f0e36fc8689251193a3aa4732822b154e3ad4ac98eb722da27645808e111ef24b3caa78f29274a3ffc6db8bb317c64634b628e3f29e653fca1294fcad8b48dc75888752d0251f45f590b510d6) (q (ReplayFast.packedGroup 2 0x4d7c71c8f5b1a2a344471283871ee2406c4ed886524022a048f995d31b1e4d6c4368b3510d6544c8739093271e553c8db925118ba09f43a9948522a221da928d2511d522accb1f8e93166a3e1c434886d2a262a9c75b8b071ca63ad48b6909314e62a24b078fdb15ea3ca46848fff1bba381c8e151b7a036) (ReplayFast.packedGroup 1 0x21b24d0cac1838907063d0480f887c9e833d04431958307120e0c9a18869203e32f49f394e9215243446b388251566)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000100000000000110102000000000102020002000000001120100100000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000100000000000110102000000000102020002000000001120100100000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000100000000000110102000000000102020002000000001120100100000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [32, 44, 53, 56, 60, 97, 113, 121, 128, 169, 176, 184, 188, 236, 253] 0x2000100000000000110102000000000102020002000000001120100100000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 16 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 60 ≠ false
    have hv : Q7.OrbitH7.ext p d 60 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 118 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

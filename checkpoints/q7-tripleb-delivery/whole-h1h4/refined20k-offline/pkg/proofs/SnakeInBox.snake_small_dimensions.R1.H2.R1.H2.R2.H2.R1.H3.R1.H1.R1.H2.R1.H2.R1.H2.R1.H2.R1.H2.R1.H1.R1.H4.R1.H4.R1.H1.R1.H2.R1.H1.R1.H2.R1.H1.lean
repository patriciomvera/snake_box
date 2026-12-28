import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba3346584d)) (.fork (leaf 0xe619431843) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62ec4d893) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11f637270))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xb4561234)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ba3646a895)) (.fork (leaf 0xda1ac3284d) (leaf 0x107607262))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x720dc1a833)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023c4768e9)) (.fork (leaf 0x13625449883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x123896)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1c2344678cd)) (.fork (leaf 0xee1bc33827) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19623445883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc4d82302)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1be35c4f897)) (.fork (leaf 0x1de2bc5382f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xe05b924c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de344678cb)) (.fork (leaf 0x1ca1d432845) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x72064)) (.fork (leaf 0x17a2744a81d) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x20220438841) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xbd5732e4)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xde1ac3382f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd219c32863)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e638c698b3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xdb5af24a)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae35469853)) (.fork (leaf 0xf21a433849) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844f821) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e27c4788b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x121812)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23646a899)) (.fork (leaf 0xf21d432855) (leaf 0x11762744c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1be35c678c7)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17627c4e89b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1288a0)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3746684d)) (.fork (leaf 0xe61ac31843) (leaf 0x12b826))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x87)) (.fork (leaf 0x1422744a88d) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba36c6689d)) (.fork (leaf 0x102a03) (leaf 0x12363f272))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb8569236)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1942682d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xba15426845)) (.fork (leaf 0x1722a453889) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16a2644a893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x124898)) (leaf 0x17e2ec5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1a233c48851)) (.fork (leaf 0xe21a433865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xba1540e815)) (.fork (leaf 0x1c22844f89d) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ca38c62865)) (.fork (leaf 0x19a2344580d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc8589310)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b235c64859)) (.fork (leaf 0xfa1d439865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1722644a889) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe2dbe37a)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 14 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x13224444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xc157b2f4)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee35c63897)) (.fork (leaf 0x1e61d439853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15e2ac5388f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae27c4c897) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdd5b3364)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b635c69893)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xea1941a825)) (.fork (leaf 0x15629c51883) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d239454869)) (.fork (leaf 0x14224446889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x103153) (leaf 0x122894)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1ea1d432835) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728e3)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1762744d81b) (leaf 0x14685c))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe7dc8250)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 12 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ba3446688d)) (.fork (leaf 0xd619c31823) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023f460881)) (.fork (leaf 0x13a26c4a81d) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x104177) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb6565234)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ea3746a855)) (.fork (leaf 0xfa1b43582d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2bc538a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63d479873)) (.fork (leaf 0x1a625c49883) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd5da4246)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c64851)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19626c45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc6d8623e)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1422644b889) (leaf 0x144858))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12781e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be3446788f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x18622c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbf57723a)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1be35c69897)) (.fork (leaf 0x1021c437869) (leaf 0x10e615266))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc558a7) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x10f195) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdc5b1360)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1d21a433829) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844e821) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23a4728c9)) (.fork (leaf 0x12223c46889) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xce595242)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1d432835) (leaf 0x13783e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ba36c6a8d3)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b62744d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x10c15f) (leaf 0xe6dc6250)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 15 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1b434865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x5d03a)) (.fork (leaf 0x17a2844e81d) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23746689d)) (.fork (leaf 0x1021fc3785f) (leaf 0x125643274))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba56d236)) (leaf 0x16e2cc53897)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21bc3584f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d22a452889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xd95ab248)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1d21a433865) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4c821) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15e27c4888f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xca58d240)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23646a8c9)) (.fork (leaf 0xea1cc32835) (leaf 0x13683c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63cc5d8b3)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe3dc037e)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1a433847) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x14620c11803)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19226444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc357f23c)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e61cc31853) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17a2d44e895)) (.fork (leaf 0x15e2ac4782f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdf5b724c)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e635c69853)) (.fork (leaf 0xe21b435865) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xda1ac1682b)) (.fork (leaf 0x1c62cc51883) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23bc678af)) (.fork (leaf 0x1a228448889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xea15429815) (leaf 0xd1d9c336)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1dc39867) (leaf 0x1388c0))) (.fork (.fork (leaf 0x102145) (leaf 0xb255d2b8)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe95cb252)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1a23346288d)) (.fork (leaf 0xe61ac33863) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023fc60881)) (.fork (leaf 0x1422744d895) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x139842))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb5563234)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3646a895)) (.fork (leaf 0x1da1b435865) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xea1cc1a833)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13625c49883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd4da2246)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c66891)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e6394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11f88e)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1358ba))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x110197) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xe0dba24c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233c6388f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x7506a)) (.fork (leaf 0x17a2744681d) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3344e85d)) (.fork (leaf 0x12622c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3646b897)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde1ac33863)) (.fork (leaf 0x1762bc5588b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e638c59873)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xdbdb035e)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21e434867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227448821) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcd593242)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3746d85b)) (.fork (leaf 0xf21d42a835) (leaf 0x11862926c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1be36c678cb)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13e2744d81b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe65c5250)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca1d432863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x4f01e)) (.fork (leaf 0x1422744a81d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb956b236)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1da1b42682d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xea1942a845)) (.fork (leaf 0x1622a452889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16a2744a893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd85a9248)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a233464851)) (.fork (leaf 0xd219c32849) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xea1541a815)) (.fork (leaf 0x1822844f899) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x19a2744680d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x120890)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23646b859)) (.fork (leaf 0xfa1d439835) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1181f5)) (.fork (leaf 0x1722844c889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe35bf37c)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(bitC h 57 1 5 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 14 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xd219c31827) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x11620c05803)) (.fork (leaf 0x14227c4d897) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19224444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11e88c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1e61dc39853) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15e2ac5382f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e27c4b893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12689c)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e635c698c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xee19c1b827)) (.fork (leaf 0x1c629c51883) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a224446889) (leaf 0x140850))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd159b244)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21dc39837) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb155b2b4)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b627c4d893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x129822)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1da3446684d)) (.fork (leaf 0xe619c31843) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x720d419815) (leaf 0x85)) (.fork (leaf 0x17a2744d81d) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e43a869) (leaf 0x12263d272))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11b806)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1da1b43584d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1722dc1c837)) (.fork (leaf 0x15229c52889) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd65a5348)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c234467851)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xbe13c0f80f)) (.fork (leaf 0x14227c4e891) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da394718a5)) (.fork (leaf 0x19a2444688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe214426849) (leaf 0xc758730c)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c23646b899)) (.fork (leaf 0xf21d439855) (leaf 0x11462126a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17e2dc578a7)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b22644b889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe25bd24e)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19e32c6388f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12d82a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2402803004003004)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c237c6789f)) (.fork (leaf 0x18624c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc05792f0)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae34c63897)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x134838))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023f44087d)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ae2644b893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdcdb2362)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1b635c698c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x7a0d416825)) (.fork (leaf 0x16629451883) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23a472869)) (.fork (leaf 0x16224447889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xcf597242)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xea1942a835) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1b62744d88b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe75c7250)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ca1d436865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x6a054)) (.fork (leaf 0x17a2744a88d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3546689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125e44274))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xbc5712e0)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfe1bc35867) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d22c454889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63cc71873)) (.fork (leaf 0x1aa2744c895) (leaf 0x142854))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x12581a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a433829) (leaf 0x130830))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1c22844f891) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xcb58f240)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646a8c9)) (.fork (leaf 0xea1cc2a835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da394668c5)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13e2744d893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe45c1380)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xee1bc33863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x12222408809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be35c6785f)) (.fork (leaf 0x11e23445883) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61cc29833) (leaf 0x11161b434))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3545a895)) (.fork (leaf 0x1de2fc578a7) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdfdb824c)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e636c69893)) (.fork (leaf 0xe21b43582d) (leaf 0x106605262))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de33c5786f)) (.fork (leaf 0x340580a012223846010) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b632c4d85b)) (.fork (leaf 0xee1cc33837) (leaf 0x11e635270))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb355f2bc)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023f47a8bd)) (.fork (leaf 0x17627c4d81b) (leaf 0x14785e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xea5cd252)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1da3346584d)) (.fork (leaf 0xe619431823) (leaf 0x12a824))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023fc70881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x101147) (leaf 0xb4d62234)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b235462895)) (.fork (leaf 0xda1ac3282d) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15e2a4538a3) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023c4688b1)) (.fork (leaf 0x16625449883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd45a1246)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e2344678cd)) (.fork (leaf 0xde19c23827) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e6394718c3)) (.fork (leaf 0x13623c45883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11f80e)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13583a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2bc4782f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe05b9370)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ca19422825) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x73066)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3746689d)) (.fork (leaf 0x20220430841) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbdd742e6)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b235c63897)) (.fork (leaf 0x1de1bc35867) (leaf 0x10d613424))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xda1ac32863)) (.fork (leaf 0x1762bc558a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1e638c69873)) (.fork (leaf 0x1aa2744a815) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21a433829) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1422744c821) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x121892)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b23544c859)) (.fork (leaf 0xf21d432835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1a233c668cb)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe5dc4250)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba3344684d)) (.fork (leaf 0xe61ac31823) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x4e01c)) (.fork (leaf 0x17a2844e895) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x104a07) (leaf 0x13a844))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb8d6a236)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfa1b42682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xda19426845)) (.fork (leaf 0x1d22a453889) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1aa2644a893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd7da8248)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21a433865) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x13a2540e815)) (.fork (leaf 0x14227c4e821) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19a2744888d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x120810)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1d439855) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x17a2ec5a8b3)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e83f07c0f51e43905a074)) (.fork (leaf 0x1b22644a889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe35bf24e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1a433863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be36c6b89f)) (.fork (leaf 0x15224444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x11e80c)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61dc39863) (leaf 0x110619268))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1de2bc558a7) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x143856))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12681c)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b635c69853)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x131832))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x7e0dc17827)) (.fork (leaf 0x16629c51883) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16224446889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xea15429845) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be36c4d85b)) (.fork (leaf 0xf21dc39867) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb0d5a2b2)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17627c4d893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe7dc838e)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ba3446684d)) (.fork (leaf 0x1c61ac33863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x720d419825) (leaf 0x5)) (.fork (leaf 0x13a26c4681d) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e43b859) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb6d66234)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3544a855)) (.fork (leaf 0xda1ac2682d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1722d41c835)) (.fork (leaf 0x16e2bc53827) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1a626c49883) (leaf 0x141852))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd5da4346)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c234467891)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4e899) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d2394718c5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc214426849) (leaf 0xc758723e)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21d439865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1722644b889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12789e)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de33c658c7)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14624c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1021c437851) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023e440879)) (.fork (leaf 0x1622bc5388f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16e2644b893) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdcdb224a)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e635469893)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x14227c1081f)) (.fork (leaf 0x14e29451883) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23a4728a9)) (.fork (leaf 0x14224447889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xced96242)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1f63746d85b)) (.fork (leaf 0xfa1d42a835) (leaf 0x1378be))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762744d88b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe6dc638a)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 15 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1a432825) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x6604c)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc2f83f) (leaf 0x125643484))) (.fork (.fork (leaf 0xba14426845) (leaf 0xbbd702de)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b235c69897)) (.fork (leaf 0xe21bc3582f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xba16c2a853)) (.fork (leaf 0x1722c454889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x16a2744c895) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd9dac248)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21a433849) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822844f891) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e27c4888f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb615429843) (leaf 0xcad8e240)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646a899)) (.fork (leaf 0x1ea1d439865) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ba354668c5)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe45c124e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1a433827) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x18620c21803)) (.fork (leaf 0x1be27c4b81f) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be35c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f2fc)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1e61cc31833) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2bc5388f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x144e82502))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdf5b736c)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e636c698c3)) (.fork (leaf 0xe21b43584d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7e0ec1782b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1a22c448889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xd259d338)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1dc39837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb2d5e2ba)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe9dcc252)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da374688cd)) (.fork (leaf 0xd619c31843) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2023f470881)) (.fork (leaf 0x1422744d81d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb5d64234)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b23544a855)) (.fork (leaf 0xfa1b43584d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee3d479873)) (.fork (leaf 0x16625c49883) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd55a3246)) (leaf 0x1171bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a233c66851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xba1340e80d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da3a4728e3)) (.fork (leaf 0x15626c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc658523e)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x10413f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13225c4a889) (leaf 0x146685508))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe0dba372)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 29 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1a233c6384f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x79072)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x14622c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1be35c698c7)) (.fork (leaf 0xde1ac2782f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xee1cc33863)) (.fork (leaf 0x1762bc5582b) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdc5b124a)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1b635469893)) (.fork (leaf 0x1d21a433849) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822844e821) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e23a472869)) (.fork (leaf 0x19e2bc4780f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcdd94242)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfa1d432855) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1b235c6a8d3)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762744d893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe65c5388)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 15 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ca19431825) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x5b036)) (.fork (leaf 0x1422744681d) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb9d6c236)) (leaf 0x1722dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21bc35867) (leaf 0x133836))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xde19c27847)) (.fork (leaf 0x1722a452889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2744a893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd8daa248)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233448851)) (.fork (leaf 0xd219c32829) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844f899) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea394628a5)) (.fork (leaf 0x15e2444788b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc9d8c240)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1cc32855) (leaf 0x115623444))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x17e2ec5b8b3)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1b22844c889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xe3dc024e)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xee1bc34867) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x12620c09803)) (.fork (leaf 0x1be2844f897) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1be36c6789f)) (.fork (leaf 0x15226444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61dc39833) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1de33c5788f)) (.fork (leaf 0x1de2fc578ab) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdedb624c)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e635c69893)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x105603262))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1c62ac51883) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1da3946686d)) (.fork (leaf 0x16228448889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd1d9c244)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1f636c6985b)) (.fork (leaf 0xf21dc33837) (leaf 0x138840))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xb1d5c2b6)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x17627c4d88b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1298a2)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 13 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba3346284d)) (.fork (leaf 0xe619c31823) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x7)) (.fork (leaf 0x1ba2744d81d) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb7d68236)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b43282d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x20230440841)) (.fork (leaf 0x1622a453889) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13a2644a893) (leaf 0x13d673282))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x124818)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1e234467851)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1822844f89d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea39471865)) (.fork (leaf 0x19a2744688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc7d8830e)) (leaf 0x17a2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1c23646b859)) (.fork (leaf 0xf21d439835) (leaf 0x114621440))) (.fork (.fork (leaf 0xa611421803) (leaf 0x17e2ec578ab)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422644a889) (leaf 0x148689288))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe2dbe24e)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be33c6588f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x640a813024043084)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x18628c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xc0d7a2f2)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1348b8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2c45782f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e27c4c897) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdd5b324a)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xda19416825)) (.fork (leaf 0x1c629451883) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239464869)) (.fork (leaf 0x1a224447889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x101153) (leaf 0x122814)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1be36c6985b)) (.fork (leaf 0x1ea1d432855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f63cc6d8d3)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe75c738c)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 12 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda19422825) (leaf 0x12c828))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x6b056)) (.fork (leaf 0x13a2544681d) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3546685d)) (.fork (leaf 0x2022043c841) (leaf 0x126645274))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xbcd722e2)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1be3646b897)) (.fork (leaf 0xde1ac3384f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x20238440861)) (.fork (leaf 0x1d22e454889) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x12589a)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ae35469893)) (.fork (leaf 0x1d21c434867) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xba16c0e81b)) (.fork (leaf 0x14227c48821) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15e27c4788b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb615429813) (leaf 0xcbd9031e)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235464859)) (.fork (leaf 0x1ea1d439835) (leaf 0x11762726c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3946a8c5)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e2744d88b) (leaf 0x1458da))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x128820)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a233c668c9)) (.fork (leaf 0xee1bc33847) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be35c4f85f)) (.fork (leaf 0x13623445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc4581300)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15e29c4782f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x145683504))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdfdb836e)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba35469855)) (.fork (leaf 0xfa1b435865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023c4778e9)) (.fork (leaf 0x12e25449883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x123816)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1ee1dc39867) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11a804)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1478de))) (.fork (.fork (leaf 0xd619431823) (leaf 0xeadce252)) (leaf 0x1da374668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3be73980ef1ce9091e5438278848b0fec263424381ba1f0c44b424193562b644d8423f87562a6c1d3423d9b3236ba075ce0901d6382a119ce95046508ee3e48a20847324ec50f4237953a131211ac3fb098103ce0798e9e846703cc74e4231927e287a117c4c7150a12fa114ca1904f62a0c0d7422785e61f3451042218bba163210fc92512220ea210ec4dd0985086e72184591c89086674484ef1d15085e4be846a841f20f455b883a841b286c40b8ae3102903ce74c80f31d3507f60fe8a14841728542b281ee840b1c1438180d883a321dc0e842038ede2b643ba41ff943e21bc0c389df033a1c9405180dc83fb18f4562863e83df28543cb85e10c79076604c80dc83af1c0437f80d883ab287c49788ba83a321d406c41cd9082210c51941c5924a24441d541c3812e03720dec42b152a10b2068c0d101b906de41a8ae3106506d63e489bb12b506c613d8a18817b02f450e41af84ee28620d6c87d0e0217a42c641ab90f603620d4c5bf143d069e37d8186834703740c087d3107500de5108427085e00dc22a80da833f128425186c4833b22cc05d88b8830f277c38f4183944e26bc57789aa8303211441f80dc82ff18b4509417d880a05ee27e84be82ef230c0bb417986ce0da406b40bd817a224c0bbc8c701b905d627e84ff0e4905ce42d885f01b102f650e888f017a224a0b8c10b02df0d7c1ad80d682d30d941b180d682cf3aec7654101820234420b1c1011a1d05860808d0c82ab0404685415382023422076c0ed1855053e0768c28829b03b4613414b81da30920a3c0ed184503ee07d8c1c828b03ec60d414381f630620a0c0fb182d04fe07d8c1481fb03f4600413d81fa2ffa09dc0fd17f904e607e8bfa826f03f45fc413582322e62096c119172d04ae08c8b94824b04645c9412380ce2dda089c11316cd04860898b64822b04545ac411d822a2d5a081cb49023a040c59d411f823a2cda08dc2f10f9e288208bc9c10b421c52088c85d143d042e1dd83a8820b1b3c55b86cc820334140008d068057286c191802b065503fe5b78b710113168c0448a1c81fb2fd40718bf681f73044609868a81db307c0738c20819317c40648a1880d32f240768bca8017002c5ed8bc9179603dc005810902322f6c0348b8917322eac0058bdd17822eca07bcb9d14ce2e7a034cbcb17922dfc52c8b808017047c0348119173604245c6811716fa044c5b680fd01f603fc080810501ee002c7648ec715f9002e0058b0a81ef03dc58c410582162c8a080c105166103fe0808b4081f703ec5a840fd82222d7a034c1190212019c0898115175e2ec45ce8b9f17322e245c58b7f17022de45b38b5901fa040c07f8b3916762cd45948069164d03f65a48b43168a03f408d411f978a2eca08ec11d164a037c593411d81fe2ca208dc639142904665c780e517210426033811716f5019e08c811b0212040c07f8b4b169a2d1459c8b3b166a2ca40338b26823704545ad411982262da208bc117022a04445ae411782262daa08acb5300062d52089cb6101c22d8a088c0fb02122d3a07dc10101f62cfa080c10502022cba082c10b020a2c82085c10b02223b1c7628afa8223002c584410b81ee2c5a084c0fb02062cf207dc10101f62cb2080c10502022c7a082c10502123b147618af88213002c583410581ee2c52081c0fb01fe2caa07dc10101f62c72080c10102063b0c7608af68207002c582410181ee2c4a07fc0fb163603fc0808ebf1d7a2bca080c00b160103fe07b8b0e81f703ec07f8ec11d7e2bd207fc00b160503ee58880f7941e2c32005ca0b15fd00260048aaf001503d60048aad001503ce0048aab001503be0048aa9001503ae0048a9f0015001e0048a8f001500160028a43000d039e0028a41000d03960028a3f000d000e0028a3d000d00060008a3b0005038e0008a39000503860008a370005037e0008a35000503765088a0d145d036e5078a0b145903665068a111455035e5058a0f145103560058a050011034e4c1800a81a31fa400340cf8fca001a05fc7e3000d02f63f0800681771f7400340b98fb6001a05bc7ad001502d63d4800a81671a7c00340b18d3a001a057c69b000d02b634c800681571a5c00340a78d2a001a052c693000d028e348800681431a3c003409f8d1a001a04ec6750005026e33780028133176400340978bae001a04ac5d3000d024e2e88006811b173400340878b96001a042c5c9000d020e2e3800680ff162c001407d8af6001a03cc577000d01de2ba800680eb15c400340718ade001a036c56b000d01ae2b4800680d314fc00140678a7a000a032c0070a760012031c0070a720012030c0070a6e001202fc0070a6a001202ec0070a66001202dc0070a62001202cc0030a5e000202bc0030a5a000202ac0030a560002029c0030a520002028c0030a4e0002027c0030a4a0002026c0090a3e002a025c4ab001101161f6800880870fac00440418626001201fc2cf000100f60be8004806f05ec002403582f20012019c0a1000900c604f8004805f019c000402b80ba0012014c05b0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2ccc07f413582ce04d417e8eb0826b04d475c416782ce0adc17e8eae856f04d475b40ef81de39c415b8e6681df03bc73d4301860239bc15b8e64860303bc73c42f585ea39b415b8e6285eb03bc73b416382c608c4703416381d6384a0b0c161046238120b0c0eb1c2105560aa82311c0105560758e0c829b05340aa82f91a5d05561628d3c829b34fc6a4414b8296053417c8d2c829b0b1469d414b9a7e351a0a1c14302960be4695414b858a34e20a1cd3f1a8905060a0814305f234a20a1c2c51a6d050669f8d42820304040a0830919e9050617f8d028273058c09c830919e504e617f8d00824b0584092830919e1049617f8cfe82430554090830919dd048617f8cfc823f047c0a680f71816050a08fc1951869047608e814b028204e4604411d832a30ca07fc12505ea03fc090811d023e0c021f3c40b14450f9673483031cd50f864a2867f0de60e0a0f5c93d143d0246070809103d50a6e1f083e505350f8647283ac848b289c26b824482b3288422b8158835b03840d6417d82fa289a1eec4c5144d06760ce8a1e837b06f4510420384062862054c0e501510f662628a2687af12fc51343d5898e289a1e9c0070f5d0e1e1c38a1c879f00043dc43cd800a1faa07ac0f50a290f2e3148a128793225450e43c7916a287a1e1c8bd143d0efe4488a1c85b3000416c43b9912628721d9c81f14350ebe40e8a1a8757109c510414981c605221c6c38d143901be070806e86470c8c50d402581be00921d1c42f14410e862128a20873f10ac510439d885228821cbc42d14410e3e2398a24871711b4512438988de28921c1c0e30cf50b2e00382ca86570cac50d43298652286a1bec47514490dee4af8a2086f3205450d437792c228821bac81714350dce07a89fe86e3206c50d436f9172287a1b6c8b3143d0d5e4d58a2686ab26bc5134353934e289a1a6c77314310d264ac8a20868f26b451343459352289a1a1c4c1144d09f613e8a1884ff09fc50c43418c86285219fc0e10b190cf63238a14864b18f450a413b8eea2862095c641142904563b58a188013002428e40f78276284c07b8be917662f7c5f08beb0ca628545e58bcf177204545ce80c9173d03de192812b17962f245d98bb901ee045219dc1e705660a0213dcdc904f6372a19cca190eda2b3c3b84337818a030406b433593f20e9a0dac1b514410cce1ff80d68663037c3f885630a950cbe46d88e114650cb62398a2486030c045a3412b82562f4a10cc2191d1d0c9e10c8e8c864b04ac5ea40ff81fe2dca17ac2f517050c7640c8a1a863335d41a18d7685cf03841af82e6862f32b439a8cae862b2894241830307ea11ca189cdc91192372a188ccad0e7632ba187c81d0aaa284a186c6df03c60374185c00501b50c26675810919d10c1e65d8cad195e2a32182cd75108e35da181c4a314450b560bc84c8857b060416a80dc845f031c140420994420bb42768426840f23144608a3282f72174430812d82f6289a091ca1903220a2413f41198b76061a084c79b14320af43d08a1481fb082410380d681f708bc51340ed8322095a034c39511922872033c0df0a95002e181830501da03ec0898c0f01fa04b4091800b00ce042408c8bf117be2fcc5ce8bb300d22e7c5f08b710c0a284a034cb77171601a45cf8b9d17c22f7c5bf8b8101d218d450a406997322e1c5cb8bad178201a45eb412382462e9c5d98bbc825b2ecc0968bc117b2002c5f94305832a30e2181cc3b189104f60ca8c36822704f4181812b17b2044c0968bc286072fbc0958bd317922f2c5f68be114d62f7a095c113177a2eca08ac1031745044e08181231751040e0958303060a044c08a830102050c1607f8b7486070bd45c243019686159c5a242ff99ee001c67c42c59a6200146994231846228546fe83e51bfd08c66fe82311bfd0ade16282b7144239844bb8e5e858b286c72f84951cc10ade72f828d1cc1086610c8e8b056e3a2210cca2104323a2c1628e888433086451342fd9d5603d475641359d66002475a412d82462eb409a82f502122e22091c12d05fa03fc09142fd85ea2e1a07fc0ff142506566168c2f032a289217cca1f1a461f5c69242f794420fd401b4269995a09a465742f596fe06a45c042f397be2f84332866301b90bc66b78d831b0a35d46bb8d6915323582173c07b00dd0b7e06e80e501b50b761fe82e508610b5e51389bd0dd226ba16ac7c3103d0b4e2ee85df01b10b46721845f1c8901f636480a100fa0372167c88d1439028636280a10d910b361ac834f01b50b263ce86890d890b1e512849f08e90b1626d82c1856e2882053c4c3144d027e04f80a70d8d0ade4df84df144d0ad650a8641010a0ac632680dc855b031c1d542a9944a122c0c6846c83d707ac03742a79442120c1fe8426854b115422b80da8547104c20880d6854311f42448a30853708c450a4299943a224c56f8894810b285432080850c790a5e4478a1c8527256c510428f84a2036a146c485144905660ac81bc8517288422b815908550a1e2368a248507199c3348a32835721f40d542199d123a2c10c89c3143909ee46b88d101b909e63a08a3284ef22dc50f426d98c631e212accad04aa32ba135ca25080a127c1244265912e2872130ca25080a0976250824884b722f456188ba84b31a2438f425784f22862124c46b1449)) (q (ReplayFast.packedGroup 6 0xa5a18cc3191ad215a66a58d548a0b1fb43f880d8883f11a4511411f83d624bc11f400b87ca107c00581d31895002e08f800a89d3289470a83e71c2d0f96601815f1809059e1f28a2481ff13a407f8a130aaa059a274ca1b02ce00e407f445188a228742748505143515866f98df10abf0f445094557832211de24f84768aa325c44b780dc8a9b20e405081808a971efc149454993be27941ea4341868201b41924547943a046c2d082968a8b2aec1324543942a03742ad82b48a8328640cc853f857208a2146c977051a288229ec555031e00921e8c53d124a0f4450d453d92422872016c02d004914ee50a85bb03f9028e05186c68a7328940c8853789060e2a29aca1b030203743e283b28a6713f4264452d8a5a1382298ca1f13be16ec1b6452f9c96393410d8e331c7114b62ae80b88a5738e47234529995a1cfc65744e789ce03d2081cbb30205149e72189711c89074e62e81d318bd026650f80988a4b04f40a7452398ba1b7c62f45219906322a28fc6870d9a02bc394451d8d0e1c9c05786cc8a3713642644519995a1d0c657451782ba0e5a28ac72501461c7a289c6870e5202bc363409584ca025414b4511855606c2287c1f103e6035a286c83715c220e2285cd9f1b4d142662e86d718bd141e5118e350436116c71d8e4b0999141668982271a2913862708a1e88a3344c08d8d14813316cc1b780990e490f0e2298450811b0f0c046836c8a03277c2dd811901461c9227fc38301b113ee06e817709ef1f4c45f44f59b82375a278cdd71bd101c602f805b00e201f2277c3df142913a668982ef1a29138e24f837c89c3136c0bb836e89bf060406e87d31079136e50f8ac30b661302269ce2b09a338ec725406980d2036a266c30105ea03cc20c813d0466053a228c4511461132e6458ca0898f0ff451244c5863a2b6c1b844af944a128425741c3943e28542dd836f033a070c1a044c38e6216cc39244bf942a24ec25f44c1943e05dc06e87d3078512fe50a85bb0aca0c9213ec595067d06be50c81af14ee09f225ec727016602ac1a444bb8d0e1cbc39344b981660294393407786ea01dc1d94243943a02f40bb859f048512de50a864b0b620d0225aca2703ea12ce26e8342896328743e489cf052d12be512819904910b0627882c0895b284c325859b02fd0bbe08d82ef143912ae1818388837706ec53781c084bb062412e44a98606127c41944a787ce1252235c1810e7a11aa252c6a703220452251c5af0c961922033c54f00cd126635286a301b11256353838a890f063406b40b9906620dc05c807c890b17ec509877d0c96166c488817e86f728743e48414817f0dec05f829288ff1efc1e742bd857a286a23dc48107f911e61f383f5080a28844de834488e7022450943fd871629f41be433387fa0cca238ca2102ba1244176820915420e82170c2e105b1103e51384dd03f6029a206c2e505b1073e207840d01ad072e0e581cf01b511be26b84c888db250c4a280d888d7073439b818088c7250c20bc7d5079d046e08d87cb1435105650e8907052d102e2408a2507ea0b1a1ffce251c6d055670c8df502a90fe66e78de087e7368c6df43f19b4636e21f7cd7b1b210bfe6a88d6485f30bfc17c43ed996633221f5ccb3199d0fa61108c9c86b3321c64e430d990e328a0cac19518f104de09b8c54861330fc62a42fd826e313a162cc3f189d054e0a984171ba1054e0a984151b75054e0a9840b1b49054e0a083ff1b25050609083f91af9048609083091acd048616281210282054c68d42c5858a354a090c2fd02420fcc67042fd85be0fc466542df856e0fbc65a42b784420fb464f422184420fac6444221832a0fa463d4195828e06546324147826e051c6284137827e04dc620421986b22124428834f05bd047636b81db0619038643b859501c21bd42db82208207040c5e7811d05fa2f9a09fc103027e0adc5e840ef81de086220dc0ef08350c06180841a88c33904728445f9c7e394222ece411c9d116e71f8e4e889f387c718444d9c3e38ba225cded02c511266e38ddc888f37146ee44459b8e376a221cdc51bb510f66cc8db08877366c6d744339ae2361a217cd731b0d10b66b98d88885705346ae410199aa0402214ccd70201109e6558cbe884b32a465f442399563302210cc811925002e0058c70883f002c6374103883e040c5d2441f97422eea09acea30269053e7508134828b3a8c753413d9d423a9a07bc0f718b1047e07b8c56801703dc0058c5a8227047c62140f7883e04f40a7814501ee044c606441f823e311a20ec11f188904d6752813481e73a5c07942199d0e086220dce8504310c9e741832688333a0419340ef9cba03ba180ce5b01dd0bd672b83008463395417a41639bf6058a0b0cdf902c103ae6fb80eb0462380a075c0eb1c1d105e6db84159b42102e6c783ff9af20fe66b18309858a353a0a6cd210299052e68f814a828734740a142f99a320502162c15306120b1468b82f91a4d0b161628d34861334fc6a0410199ce040209ccce502710496671812485ff337c090415387e6054c17f8cdd061233b217fc2ff19f50fce66383f199620fbe64d83ed990a0fae63b83e998c206566268147826e30f209fcbe5023904de17e8195028e04fc6038be3026d06560ca8c3085fb2f3415bcba1176d03fe59a80fe82cf) (ReplayFast.packedGroup 6 0x1a241f044d3944e270442e8356887735546b782f1085a365c21d8dab088637042258dd708b6176426984e88b270574144850f00f608921cbca2102b6115c1cb452199760c1c18b8520848f06c412385928c5f289c37d89f513ba0d1a20fc467083e036a1f3c3e7144918b6512848b03220e2a28fc51f15861472315ca1f0fa6230c12d46298aca1e5c05046279aea21446bb462584aa32da311ce211c4d1886512848b0929165620f8594897f12fc3ce8a148c3f135407a448d891a0a3450d4083943e231c041836e89c728942718a7904d501f6411807c8b4f169c50e461b800a03722cac4670b290c962db83248b4f169c05e4603943a230c301461984a60934518444f944e18141a9429f99b60a7c66c40f7889e03dc30b8c5281ef03dc635461798ba317c53f8c4a80cf17ac033461588da13fa2c2c585092a2862307c7910f3a183c50c433b8512031c0c8833a82d707a4204816a8bef0424114879285f70bec16c45f3944e05a425944e3880a138a1e3c5f30bee036219fc597067d0db650f836d15ce0f1a309c1eb12760e9c307c0c7142918366d58e4b1b8238ec305cdd70bb216a2304cc3b0612319c63481d318960b12123ca19048e06c21dcc3b90b020f1450d460787be08fa302c879143d180e3e384cc8a830f04518453b880e10242d6444d942a24ec29d44279432031c2a04423995a098c65743fd884e108c6568caf194a2a3464b42c783ea0a02161c2c113760d0205cca2507fa0b1c1be83030171058e0b182c28287058c2264125824a050a227c0f718d90b0e161844e829b0b0c716414b829611440a68d5e8c03052c6ad45ff829635620b0cdeb02c116b606585ac8bcb03242f28a148bfb287c4f245fb819217fc50a45df819217f450a447f80ae11fa2c5c91d0bbd158650c87970ac1160e02e85828b0f28944be858706f915b62b68a2484bb0974512446390ea118a23dc47b144911d61818474861f0c3c50d42d190920b34428858a83c3390c72282d103c116062c08a1c898b131450d440b88162892184c41d061106b62cb85b90359166637385988bf307ac49d892f142a031c1d645f593be0d1a2f8c4070812035a0ebc40903ad17b616c80d683af0f9c20383f5080a035c5108a2701be26ec0eb83568bbf16842ef45e98aa60eba2efc7c9139e226212dc25b143d1776240838a8bb727e448045d99bd205822ebc7910171175634484028ba7287c42e89df06dd16b606680d6880719fc1c144018802100c06b45998b3216b2064c0c91425112e225844c8ba335346aa4147828e065413681d318950e6e1cd8a1f06262872281cdd301d7140c6f280ea8b9f259c72245cd8df21bdc06c439b9b920e6c6e5412997c22f7c0948a130aee2852278cdc109e205822e5c305143517266ba8a991aed0fe61fc81548b8f24dc2b28836869b24dc4858900822b286408a8ac7069917163318a1284fb1c945668722831f1b9c2dc827c8317062c0c780d680630894018822a8b87325c18b8ca1196d170617a84d38586134a2dfce4b05e90a3e49b8a14849f093c14745bd86ba13742644341944e13f40f683dc83870d0428a81c28b6b16e438081868b5f21b443880d88b5b21c42dc833e862332b465783110e8a28ca17bca2109da0bac17b4307997a0c1c64b8ca08187030c01244658a52146406e41e188ca28c20ecc5150e4a076413b41dd83ba078451845ab9bae392c6f48e3b02c216a61618e2a8b4f167406e446788ce288a2d2c6030c0203622d1c1a906d9167e37d89df13650bbe2cb87c101b1046e177811b1435166e3be85a1079516562a8800301b5152e51080d908da152a2c9c1090e4d16466b08d7f1b020c146a682fe8b1f0ecc03b80cf01b9076e62e8c5f03b6078c06d42b18c960ac2095c565025508d651384d70469103e513858f0826103c151458f944e13741ec83d503f205a2207c169081d163626c85328b17039c06e4571818e284c064813a8a8f09d409d85f1142511fe236847e8a8b28744e08546879f046c28283ce899b28742a283be867328642f789f90671059e0b38e3d08c215c426645618bc204ea283c1670a0d13a60b384cc88971584225415589d215840aa423182ce08c2075c56101d510761f2841c85f3114417c414388a2050a16fc3e501fe0b7c667414b88a2052a215c4510855044e1f28112826f03fc1f2813681ef0f9407b412187ca114407f812087d30f9407f83e8856f0f9407f82b6828303fc1f284510282364217ec0ff07ca0bf22c4c0ff07ca0b7c664419587ca03fc0ca414787ca03fc0a3413f87ca03fc09f410387ca03fc081422187ca03fc1108ca28843002c210430182ce0c02077c16701dd106e0b3841a85eb059c17a444f89d2113a226c4e9089905862b0816082c715846f781628a0713a470d42c389d23872113c5e70bd603620dcc92306e5046e08d822714390026281849d07c60b0c004416b82d60522014c1b9005206fa2c3c3f5144516160c88a248aff287406c857f0f7a0a5a2c1ca1500be156415a4581877e2b6c1dc457f90d221ac06c42199aea08646bb457d995a099c657457b944e1bec4ef83528af316cc13b457797c2194c5ef4575973a2e7c2f28a128ae71e5c36745719c9a38d471c456f9c861544722456d891606442b5c38b154a0e221c2c92f1201022608d83850112))) (q (q (ReplayFast.packedGroup 6 0x1a420b3c1671435124e3658a18851f1fbc14744178a2228721e7c69d14390bde42d841684cf17bc133423b8916286c246848304760832010c021003a0bda02bc05700b20f3a23fc05308fd0cbe249832e896312c450e46258c9e2882268c62509a117066e085c08dfb241c1c246f389b20d0a048cdd71b663702045c07b012101ce04580728b131bcc07542f98b120be237accb707d50d2e1a5824e8de7374c2d5cdb31b79166e6d985aa867b285402f833c85bf0d74085412585be049215ac59b142509fe50c828903ea09fa049c0930b01052650a82b102920ad2378c8c707911bb6136830c8dd71bac50c429f85ea08c414f46eb84021942304c6090d211a566c086948dcf1e4408a46e58b521a5a370c317196d1b6e1e283bb02710f2e6e983ca87db06042e343a397c204bc5ef413394420e8c537839c82632f7c098813284af0fb417c418b8316095a36bcbb3142630ec50a8bc90aee032235ec14d1c750a1614282808b930be407283ed8d5e0fb20aacbb318761af4136800502a910666ba8d770c4e10621e5c1610b5101d603a83ca8b231a542e485908da335a435c46cf89a2095465b41479bae369c2ec8dbd02c6140c0a3441f99a218e21e0ce43083e3912197c3c1065d1b2e3c885cd02291b0e63386908d7f148c23246bd9766284c61d826d01921424179411d823a317a35dc4910d191ae66bf869486970d2c30c46b783f207ec06b46b5991a04020b3c91d02cd054e1f581528d671a3c2258dab0b57116c6e085aa8d6309b464643298a820ca2357c26d06b10c9e2688cb704da15f40ed4233864e08ca288c9bb0a211ab625986ab800a1192072cc5d18be076c072816a89a3323426845ab8b5613a2337c00505e5187e0928c8d199a134664b85c3194219ba200cccd024901ce039806e826704cc51843298652286a197c29d0c3d0ca61958a4b06510a6651084d902ba124420083aa845f2884248854282ff116c2d484d109d102d614481f5045d025e509859d0532025c19780b502fd14fe50c80c70a7d059e0c081668d53154c18e46a182ee137c06e818115c21a7e3e183cc8d3b1f244dd80948aa3390c2a88e448a87150c51043d9899e0f6234dc2ff07dd19a60518a208ccf1bfc330c6890705197632e8a208af3287c4638578867f1be419f46538aba067a03ac07502fd188e0fb86fb04ae0a2450c461387a2242c1d4433f8b720cfa117c2b9045d160e2d9871e8ab305dc2ce8298882f1f0420b44b18b4212c2292c567005b00b40128a1b0aaa24743e48374853f03bc193829e8a231f2414b45078c06169a262c7c1052d05ae36b86df01b905460a8816a828328543cb8140896732b41318cae867b0ac42c1855902932b0419e407982a20522036c06d00f21b2215eca2706ba12ca0b3c4c50aa60af2051c15d02cd00ee05780a2804f009c01d44518aa6037221dc92f0c25106642480dc87cb28641428510853f03cc1198524809710641194045943601142a0832a808b012c2a08a31008a0ec20b3c2c113760eaa0aac6610ca5054e33386690875051e334814d02ce141c31140c98cc203240a340ff8cce0324330829f02aa114407f83e502a63782080c6670cd2040234cc66902cd1a5e334850689d319a427443ef8cce0fba16fc0c90cc20b7a21ec667087908f6333823c826f032409b43e9819219841f442b78192198415b42fd81920bf22c4c0c90cc216220cac0c90cc20652081c0c9020509b6330826c84431984064822088431984210400b8cc2002c6408c9481e719a407942338cd208ca34ac6671b291a4e3308c7e8d23198463e468f8cce365a198c54f066112c648e84b08d1b057426c84308d03089c0c7467b8aba20b4417867982ee096a01dc03b004919de1d48a65076119d61ef80c7074d150e0ae84d90755050650a85e1127612dc2a141218cc2199c064812107de19ac0a0467384aa325a2a8c41f01ca1542338c007146119be65c8c8306b1097e12f8a3087d70fac092466d942a24dc09546418f921902335c5c91ac119a674885fd1d25199e6c586671b16287c4308d8c8ccf28741b08d8c89df329c18342678bbe1784277823e84c7099c13180da8cc331cc0fb8c74898f289424584c683ef07dc50c86fc8cbf289c1ae82348cbb0e8c538839e8b83375c2e0465b8b5238ea32cc7f70ff20362243c193090d195e1f682f88cab0fc41fc46538192076c09481468ca3286415980c7035d193e1fd84d90a2d191e24683888aeb0dac1d3413f819204fc50940c9973a2e7c2ba80c9142918966468ca10c4919162ff8d6c8c87287448e85a1059d17062ec85c08a2f28842418516827f04fc08185771795190650e890704c918fe245838885df287426682ef053118f60af815d052518ee0c9818d02f118d650c8289143207d40764541876e150201bca2101b60bac01b42cd9aea0b346bb428f8bf6244448080c7051d18360928cb719990b466ba82d11aed06ee14281ba80670e1c019838c827328742d08634824b0a7c0924101853e0ff46538101197610ac6688433027208f42ff84431ada112c6c1845b1b2e183427442f9853e0be231cc29f027110a614f84288c6f0a7c0804121853e04820a0c29f02810e8651084ed02ba0e8455083aa8c6b28744e08296869b178c1a64633818a011c01245e5818e284c2f284be8c63) (ReplayFast.packedGroup 6 0xc24509814f000e353431684c71986312c0a282c50a22322c65383071446286c263848b071618ec0c9862d198612541978ddf1ca60c0c24f8497093a169403884fd03da025c29985bd099e011414a80d280e326ec3c882330df6172433b851f078a141c2ae807081a726ec30184fd04d21e4411986fb0cee04541e2899d067e0bdc074855d0ac6141c06c86870cfa0e0a038c0710a1901ce5128073154a288a04bc24d04a501ce5118a251436122c0a784950c5a284c2f780730efa04ea039c0071426053c2f7890b144a286c154848b0716064c0bc82af144a127c50d84c709160e2c0c9814f092a0aa4509890b0bde001c18180d703f601cc3cb8937069a15942e389f913ee27c405c86c90be6034c04b4073944a286c245838b000e053c50982a90326127c06b81fb0c7635343168cc31876044c07b8bb3027e0c242638c4b058a14446488c831916329c183841f0bfe002c1fe81451ac235b42168495121617bc7298a151796055435d84011aaa0bc421e833700e6095c4fc8901125e287a12bc24b093e320c6b0890b0bde0c0c73f85f30d2605f407d8a1f1b6636747108e35086e0c4c49786030886193c7218901067e175c2ae82d104ad0abe16c843f143e03ec49785da84970b044dd8342829f289450d8a190c6a04f606580cd054618b2078c13d029d001e5128007154a288a003ca25143618b450c800701e21bbc24584950716092c50d862d000e03c40ea8a12849718ec509877d0ac2285433b86db0f8208c65098a190efa04ec11383e10d11075650c86ef0efa0ce20b5c5df044e0b7c30984c4827728643718791027503c65118a2514360aa4245838b032603c40f68179025903c650f8a25143618b450c84c70f22001c18b86e31cfe30ec0898c4b18a6122c24a838b0326330c7298d4d060603dc00583130a3e288c24f8497093a35846d980f11bbe0cbc31d81cf0d260af45d980fb065238846ce813f13ca10dc71a8045058a130c72181df0a2209b420c8c910d6903c63c88ae501e21a240cf855d105a136c0bb81d481e31fdc1ee8658813b076c3614007800e288a03ec597052d001e3888c3b022603dc0058c83191e0ff45128e531436122c6a68aa50942127c2b6838b18963584661819318a605140038a1f144a286c2458aa509421c4424a856d06060272003cddf0c762ecc09f82c50a22322c6538307083e17fc6b6842d0b4a287c18989bb1436122c552838b0c76284c6ef856d1986127c6b084a1092a353418187910df608cc08a86770b9227d44f7899d078a3674301823d067e164c03e826d1aee1aec6c184010c9e35542228d690d72369c6e18dd70bb2058c18184a1093e286c2458aa5142608cc2e48603071618ec33b83c5067e01f46bb8497065e12741db825f0626377c2b68cc31ac2320c7298d4d1b6636f46e980eb029a05ac27e81ed0a6618642678045000e0a5433c80e90ac6157417785a7040e1a1c078416b9b3a325c1ac865705fe38d41f78e3b07e2118411840f18daa1b32074c2af09420c0c0cf86c90d1605ac12582cb01d203c41d346798d1219e441786c48b4b320c50d8e7f01f6073c3498a1f1b6613f410e8e21062636741a7409d8e26284c3c887f70ff2173457285ef092609a409d89f713e203642d2877b013a1b142ae882d04b61c1c0bb47138f221fdc3fc85cd15ca19e432c8269142519e634486c50706157433c4711944a286c50c86350c5a104420985ac80db01b406e470f8e522b0c25d40b181620d22384c68708d61c9a198c269044e0cc406c45c38b861002383c6d5040d1c162a780d88e031b4c36a8a32856b284c48e854f05691b3e570857882a717fc0a946cb9cfe051c6ce821d857a2a9c10e468f954e0d0a097c6570a5215f43478be117be0bcc097800509651afe3be85608d33040c16246798cfa20b433c46959ada189e6c1864e869736cc1f841cf83f6073c0fd81f901ae05e41a545c986ba11361dd867687ff05e4096421d86ba087212bc60308ca367464b8c8b19420c9c2008d551ad21ae46d38dc31bae050c22d84e91c9638ec2d485d902c2377c6e988eb07e6141c1f7850904ae0bfa1ecc5110a420d3e64b8c8b069e3284193434f9ac2353450d841f0bfe35b4216823d0886112c2008d5505e235a43278dc11bae17642d486991c4e03ac6e98dbd1b4e1ae434a8d751aee189c17f8849069e11942e443278d9e0c9c65b826d000a1afa118c3f901df38a471c8e4d05ea03bc09e8231029d051e6b68d83087a110c0a3434b85b210fc07d432989e60f62129ca1b04a60d2c1944233942a15943ce844c816b061405a41479ad2193c35c8dc1028d08c611982311c8e392410d8e2107fd1aee6418c8b061a1b3a2d2c7910fee196424c86890d9916666e18dd683bf31740ef8c5e86830fdc26c834085f3320c15b86570ce60be21e4cabd07910f762d2859886a313cc26783dc869718641a8834a8d3b0b04266433f80c2016c2d342698bce0cfa12fccad195e09a412f469387ee1aec26c843707b91a3e61d865705f2146408ec11d18b9165672185951c89164e62e816b18bd162673f86990b12389a214c015001a164a0a5c429029518de31b814a885710a421541458c6e10aa079c0f3028904f6079813c887b1a3c21e46918d1e36b2327c68f1b5503de07b86928c73334c31c451198d2)) (q (ReplayFast.packedGroup 6 0x36cc50f8071005a001c27e81fd093e0c143e4891d0586053c6b08c3b022603dc0058c4b18a604fc162851119220ff472983131bbe0c0c6ce86030962133414b85931906165c136813d19161aec65383070c72052c219823d088607bc50a833b198610043008d6d1b06193c6e08dd70bb2058c069863b02f20e2c06f848d0916120c11d8d4b1c42154c6aa85a902ee35a435c8da70b1211b412681b50cfa1412069c3131b3a127c1828d611876044c07b8c4b18a604fc1628511192212c46418c8b194e0c1c3e4891d0586053c301859304da1aec31c8303099a0a5c2cb81ef142a0cec66184010c0235b46c1864f1b82375c00583fd029610cc11e84431bbe17640b18bcb03da13f424e84970a66146c26784d51c4216a409882f91aae35a435c8da71b7a374c0758e27069a30ec181849f0586180c3e484cd0962247414b859703de2f2c50a833b1986312c0a78593092e12740f68533099e135409882f90cee04b437584731ac20bfc6a58621076e15043c886fb0c320a5408a822d01a62674401863c869b38f41f7846107e20fe471a80ee83fb07b42de413182622f820f7c1ed127615940db87d5114607bc37587970bc212643248629056107be0f781fd0212048a19ec3eb062d0c963cb86a309320f1c192427f84fe06da19cc56300cd0ca6243838a85df28642d686348463130c12940938b66231c049872482cf15943f6837482a7026412941479c421aca038ca23144a127c0038a1300e2162c4e787c90606247450f8233029e025c3c886e304d2095c1788177030208c2038c071144501de02e833c80e328941818007093e284c50f8233012e09a417887911876044c6258c53176604fc1628511192e03dc6488ca50a42002c1fe8c8319163284193863902960c146b08433123a00b46ef87c900e238d45128303000e127c5098a1f0466025c13482f1062636cc61d81131896314c5d9813f058a144464b80f719223294290800b07fa320c6458ca1064e18e40a583051ac210cc729891d005a377c3e482c11376272c73f814703d624ec494893915c22f2c0aa835900ee287c0b583290af101de0b3863b06ba0e2c6ce848d0916120c03b8d4b05de38842b7815282cf26ec16083d504960e9c21f81fb03f203142f64147937639fc1608303093e287c119809704d20bc41898db3060a3584729891d192e1f243158147143e018402d816b065213820a3c2530b2614a4136835907d618040a3833880e3053c1bd893b179605541ac80710c760d741c58265091a122c44e889f0b1e0ecc343882900761c82038c1eb0606287c119809704d20bc41898db3060a377c3e4843b074e330c200860102ce0d340384167893e08cc06287c9123a053c134879106060604286855d02ee141c44c85c9039a059c1d786fb08c60a3430e84990a8e0e2a1bdc303093e0bc450f83131b660c146b08e53192e1f2431582530b2614a4136835907d618041a68e7f028e01c21bac50509320b22038c6870a521e4424f8d611ca60c0c07d85fd00e2127c6b0848d0916120c6a58d550d9607dc25e4071871612540c8851d198607dc03886ca869b1e4437d84630932147a0a3c63b06ba0e2c6ce848b0ad2051a19cc68713760b0411980970f220c0c1ea824b0a9210fc0fb81fb03f2147439382d901ae1a9c24a803b066e1234292432986ba1522178c791143e1fb428284990dee1a24362851f0cf505866e98160805b289401684a114450bbe2948519062225cc0b342df8a520bca165c55504750abe3008d6c851f37540b042838aba20e213fc7d50931095e343872f0e1d094e0c084df0463157428641cf893213fa0e6c35d154a087420781fb03f210fc2f640b995861ca204acaa50916073c0c9838a80f3063403c402d942602e451280070462288c0f689070f920c0c55284fd027a0b0c2de864106f6025450f87ef0bde241c3e486fd118a27e44fb89f107ae05e431d83a507161234245823b076600b42c786110c3a07342b386d30f1600ec1e942319446001c05c8a13144a1f2411884dd06ba2a943f787910bde241c50f892f0dfa15244fc89f713e208740fb81fb03f2026415780d703260e2c246848b07661c240b34231943e127c3f787910bde241c181892f0dfa27dc4f882310faa12a412d883d0aba2314463846b039a05dc3698687020a1d6c39488a50e4d0936246848b09060ddc14980ad0b1d08c6134849f0f220c0c24c83310d121bdc0cf851f0aba156426f416b8b3a1bc2074cc971906312c61d8bb3027e0b140748a1282a32f841418bde829f16744638898827b06340a8412f89061a32074c15506b204ba05cca13000e1fbc5128a190322001c48387c90c6a09fc0fa8097027a032c06683a502120a8c125838b0a7212341ba83b3144628542fd81f506060a3c3368565107e18441588415013e08744ce8292812f28640c8863514c609fa039c15f005101c632b8d56800f28940038aa51445001e5128007029e01cc0388a1b091618b41c584c70c76288c50f8a1b092a284c04b80b909fa286c24a8a130b42273c2e48677078a0a5c3e0823101f502e650a85e10f2e159449d84b70171025e3be85a1139e0c0c37182330f2204ec28f85c90cee05ac1e286890ca6141a038ca1f144a01c45528a2280e330ec08980f70016320c64783fd143601cc5128bb3027e) (q (ReplayFast.packedGroup 6 0x14aa0cdc24302ee0f220cbc19b032d05960b281c884b3173c7214231831218fa0cbc19701ad08be1fd837c843332dc31c41cd8e7e186c1314045808a28920cfc5ff0d29059e342867d0c29053e50985eb0569051e2dd8724808b01142508a2282030c0c51240d195ce190a04ecd830879025632b831705f101e617c83e900f1024e1828d4c80f30c5c32b40718f92150a022c0451445019e6b083050d350116022849f1449011661d81131896314c10c80450dc6325c07b8c83191e32940a7800b07fa019c14986f90dee1bec049807110b2287a038cddf143e216c0b9849901be01c42828339142501c66a6842b176604fc162851106d628947298231154a330c2d24045808a127c512406b8a3215f408e40458126287c42c806705260cbc10c879112fa216c42f84990a3e377c42e8e7f00e20c4c6b0806b1a9a0dac61d81131896314c64b80f7001628947298231012a2a9424b849d0916330c1eb8351057a1a4c5d98677008a38d421b85fd1b3a38846d9813f076e077c72182c504be1b0c1368425192232340a28ca5020209dc261841880d701ac24f8a2480d7019c049829306d608643c8897d00d6287c573885b10be217442c80710932147c07d85fd087e110411787c912fa289404a848b00f2092c15e838b0cee0b641e28487066e0b3c50983a708e616740f5806f04a606a412c406780ce127c5124067812608644be806700e2287a035caa51449019e5128a1b0126086403586f70df2141450f885b02e612642b18067142501ae55282f11986286c1828d6105de352c049829306d608643c8897d1876044c6258c53192e03dc00580fb087e10dc2fe8a1f1b6618941898ae710b6217c42c87c90932377c28e806b15c6059c282867705b2394c5e580e30d12247c19b8103033e1c7c39382c50ace157441685b30a2203746488005079a32941fe809d028a107c21985ff01a2286c3e489cf08061c344a382cf06f207340c98a130aaa0092068c1ad0802355436581fb01ae121c509802505960e2a035c09305260dac55282ef01f617f44be82190f22287c42d885f0932147450d84370c4a0c4c7218db31c6a10fc1788cc3060a35846a58c3b0226312c6298c9701ee002c0688c83191e32941fe814f028a107c21985ff1ada360c21e844306d603ec50f88591bbe0c4c6d985fd1cfe394c0a3885914361f241b581f903f619dc16c891f090e035c035838b01be12340b985350d12160a0a3c343043a13646ce814681a3034426188a71152153438f85630d1205ca12cc2590a090bc6049821912fa0bfc1788a2485ff287c038c85b00e10bc60498a1f093a125c55282ef052621640638191071615d424483db051207d41a88a3105560a02177c09310ba287a149c093144e217450f428b943624742a7820c8433086450942779cfe320c10e8d9d07b1053e290814f0a461b0a118ca25154a18b20d7c1090c1e06ba10cc219144a287c04b82328433024c513885d143d024e0498a22835b320c64b851109960c9a0a7ccbb0d560272051c2930b4d024e0d68ddf12fa287c1898c3b0226312c6298c9701ee002c5128e53000e127c5528a271cfa358410c8a25093e0c1450f8007144e277c6b08e7d154a06b46ef83131876044c6258c53192e03dc00582ef1442388c24180a305fe1e4437d823105fe287c134897d05e2287c4be8a25093e2a941778a2109060bfc0038a270df605741cf84590146277c3c883a10126125428f8181029d08c65da813f058a14446488ca507fa14841d0865d1b3a024c22a8459060e330c20f814b086608f4118840109a209b4284852301ca06040bb87d30d3d08c672986011ada360c327844508961a5c2d485d91bae36cc6e04219943635342458a13176608c4119813f058a18b4154838b0a22286466181930b0a32443c886fb13ea27bc28f8ca507fa14840a2841f0bfe35b421683311b3a08f46d984430432367450c8791144e1bec28f82691986277c73e831313760d5c4a2894308da089c2b182030d921df43bd8c83064a0d3c1a384cc84332884711828b089608646c1864f04ed0d1e4a88e20866305bc226432582ee1b741034231944e277c19286fb04620d1a192ca25143206441c5430783220e2a17fca2505de2884552853914310bbe5128a1f000e2a9450987c9144e26ec4ef8a25123a0bfc51389bb13be0bbc13489451286126419842ff943206442f2862306ae0c1c11d85530a9e11b42dc8597113205dc17f8514860f289450c819107150bfe084822885df1bec1ab41ad835a2892149c7c3099906b650f8007154a289c1498a1905de289c1498a190322179431189df137618b41ab8347143625144a188eb071608ec50981ad0e090bbe29c8a20852727e437d89df0af60d1c1f389bb1442028c2418a24846326ec33440d184ae08c2056c46d05260ddc05680d081d328545e580e88507120c0ae84ed0861027665d85210afa027209cc65708ca000c2594135923a04e2079c0f3026909de6e0860b0d2d09361b78ae104ed08b67258da71c7636f41e541ef94321df42f7813a836b06041414007800e28841fd84830a85053e286855d0d41034e3c886e304ad01c650a856512760c9425f82c9078d001e51280070942288a035c8450a1a01ac1d74007944a001c5528a22805b104c20882ee800f288c5d98a251426) (ReplayFast.packedGroup 6 0x1b6314806c830f0364282833882e32b7418e416788f2288a043c727010e1c7a099ca2503220c5207ec35d08dd02d65128481045d01fe50f87d306d901ee1268a1e800709ec001806880e704243c881b08027287c0bb87d310b2096a006c00d0bd6284a006c00d144e287c3af85df0eaa1d943b4801313be01cc03d80cf02ce01fc30281d108da042c34483450cc2286c08c871f12a625544ab8a150b6622b444d81810cee0f34509855f07c101ee5118a2103220fd4241838a80e717bc50940139426178419d8a14801b288c006820109fa1022006c0731446101450f800d016a1d7c3aa8765032201ec50985e10bde28542e4835d00261a2433085d50172057c14481f509ba08ac0e6855d042e1b12009ca1b002612d203dca23080a28842418191071501ce0fa8a13144617ac2f3840500e611b415e4073880a14e4510400d9426177c0c885e1142a009c0068073066614e2039ca1f00f602d4510800d0bde179c2f580030ebe177c3aa87650ed2064451180fd08da277c14483070216286c0098059073a1984344815f020a061c10f807303c616cc24681c101ba155409940738bce17ac3af87650ed206440dd807282671f1410640fd944e0a8c1ae84b480f7178419d8a148027179c2f58012801b178450a8a1f0266288419d800c8027141411381d1068d00361af80151446077451185ef0bbe004c0b88a1b0bce17ac3af87550eca1da4236807b01fa1414344800c80f7277c00a80cf068a0b5c0e882c10d120a24287807b071208920eeca2709ba10420ddc405071504ce51183f50a7101ce513846d019e0744330828900e503f62f785df002605c450d835f002a17ac3af87550322101407e8a1f0266120c51084dd0a66104416381d10d120032099c5ef002a03f450f84050bbe004c0b88a1b06be099c2f5875f0eaa1d9409984dd0a6610444d181d10cc21a2405c8187015616cc45488ad06c104ce2028a1b06be099c00180b50ebe177c3aa876503220bbc1c78101093a125c0998a1b03220b1c10e41339442135c2378533085213cc21b851d098604cc0c084df023617e414d83bd076a0c8451881dd037500360c381a900190d860c0820e858f004c2f08a150bbe0b1c00681a90786089c1a3c7d508fd02d60c88a23016a120c1a340b5816a28843b48361019e287a1b0c19104c2288a05aca1306c2178405a8a1486c30d8450e8a2710ba287a1b0ca2114461d7c2ef87650322100c50f88f906c2042c50d84130876284a209ca2713be21d420a8af1142617841138289142a038c15c84128877178405a8a14882b288c3af876906aa0f9c2574413850207cc10f866112aa255c1ba820d0aaa065a208ca2701fa029a204c4050b79100e2018a130bc202d450a440394421da40678a1e87df120c1a343ed87b60ed41d643e188a208321e9cda71b861124225845b07a613a21a5c0eb069637521dcca1f0b66231c4ef885d0d9e174a053ca270d1e029a1d7c68b02da1c7a190c55506420eba163c289058d0dce48e89cb12ea1e0c1b943b3944a1284202838e80e3046c03843a5944a102412441599442120c0ac438980b201540af815d0c2a28821b8ca1b06e20eca01cc03914350bfe510839715260bfa19ec6f3144d0c8e1dc811b0645049619e81248147287448e80a28337066c50e436b83da1632110c40507c106560ca8220832f065c1b5436f832a0e921a6c38914310b2e1658a26836b01740da40d581aa0d32006c1fb001902ce1b78a1a814b029405942ff85fe288217cc85905f10ce6352833887af1afc50c42318462289210ec21d144d05ae0b58a1c826b04d450e433f80c60cfa11bca27046e0f5a1a2ca2706aa2bb41a242418482289a05cc0b90e4d07363a181cc86830d04513426990be09a214dc55f053501a60348dc8803b007400c81da87d7288471186e487d3120c1964315862a288a104ca2102ba124410442e5944a092453c837c8057120401542a781ce09ea0e7c6830cfa073a128ca2109da288417282a68447094411142eb87ea036c15282eb05050f8627e81fc80d3372c1cd806887871bfc08482b30d12061a0b3c87710ea059c0e841bd94420fd41e181bc86070fd418142238102088a1b8cab106e10f76512848707a1033e0678a2687b3289c4fc886f019f0a4c578857a817702ec067883487a7392c71d85a90bb216ac6ec43d1944a12341c543cb83221a9c50c43c98b0a0e2a1e2c7ef07d90ede46788d514650bbe17789df07ad0b7e03c82df0cad0bee1898d9e85b70b6c17d43a58442100212dca1f125e096a1d0cdd501d50a9e510815d054d0e7e6458ca70a410e760288166844304fc20e8c530d86323411086e102490e2624c86e68707289c26c83f706850dee3c9850086f328940c4849b08fa0e2217bc50505ed0dde12e8a2286eb2894203825c86df21142f4433d856e0cf21b5c63301ad0d4651083f5054a145a1a7ca2507ea12ba1a6c73908d50d1e51283f509420e3a033cd4b00cd0036006816900f601ba193c48f09cd0c1e1ae844e824b04fc20e8c530d860b1413686bb19060adc092867307d50c0e241855685ff056c22b839c85f31fbc37e42f187a219da177c9e5143d0b660f68c96816702cc05c84b88487270412142cb8d6e1bca15ac48d06f90a4e51386fb0be909de0f583df0385098e5118e350436))))) (q (q (q (ReplayFast.packedGroup 6 0xe7a017c4830081000601780531446000450f88750faa286c3f6812b080a015c05e4053933a286437d8a1309061e4425381148083064c2b540338c7615aa017ca23080a14e2015ca1f127614c2000ca23080a18b451184050902286424a87910df600ac1768a1d05b6000450f87d513be0d640dd8329142a18ec0608a13022a0b5c3098335011207ac0fd82748057288c2028001078a28741ae84d707760e1c1e38a19005600bc509805300b206ac4fc85ef060e287a017c3a9005e0ca2015ca1d09ae0d741dd838d00661204202832b0056010415280db02b610c21e3ca23080a14e21e2ca23080a0b6c00382e48243039435786571ac21a6c1338120860f244418340bd8906150a041ca1f00b6020c05e43b7944a0fec29c43b3861e1abc094811c82571efc231406d942a1594036812a874f247420b439d9c8625b47224393944e074406742cd859a172a199c09d070a0cca1c8cc3b027d0ba662582e88713189c1a283858cd635a2014c28900510a060c88289050101f650e886b00f90dde61d830886db1a8c318436b94420fd432e40398aaa00e209fc13f0d86144430b80e486b3287c2dd835883b7195c0ed86ae868f1bb4306831504aa0d1a075c0eb0006374a192c8c50e020c921b0c4fd03da0a621acca1f12760db2155c92f05550d1e64b86ae86532894245832885ef0bdc06c410382061b0c28886170d310ba61748c530a2230ec34c40d1943a1f244e780d1096106b621081ac826f0ba409b43459b0a193a19ccd850d210cce6c2843c865b360c34843218c0235ba0aac5ff02a90c7665c8638862b32e420040f781ee323a186c0f71921002e07b800a81930324186430f81920d62184c0c9191904fe09f8308858b04fc20e410382060c220cac48d02020df20c5c18b143104960ca812484030b14512417182e2286a032c201143d004e032801286170fdc1b541b580b606d2045c0c101150056008801480ab251402a4027818a009a042c7f1067101b6042806c860f1fbc1c2418f90ee063a0d6c3fd035a18da174c10308390b8e64b8317024d0b3e08d82ce85b7217450f42b7820212843624095856e0252033c06714350b667118445089613c41f5408b86be022a16bc98f13120452168c42300050b2609483a306160bca163ca1909320f5a118ca25094208c2120ca2710ba277c12042498492289a162c48303120cb2160c101093e20f2155c7ef04a5007662e8c5f003a1b7c2a842a78b221ae214ec6a706590a6626e8297880a1322142ca1d10ba151213fc79d0d12046213cca2710ee033a00aca21002a0b8c14c42758182168c037426d944a06241d940f589d60a741de80f484cf2f845ef81290b8a0b42124c405039901c6241807084730ba406d41cf943a073c00341859432061429f422b8aca1e7406a404f8aca013a0a3c9df028d073e08d8296838f0f9c1bb41ad873e107a0c5c289031505d6155828482af125c24e8a3080e30fec038403582ae00d411541738c8e2892034c2a700d10556216842f0cd635b2095c12b1429003e0078bc9020618240e786d6822732ec16c8ca4801f288c007827f05c9039609f82c4801f003c0728bcb020618240e781c71876312c162815481cb003c13f8c3b022607dc5128191031229e46618c4b079210046298a1307ae07b40d682c5027e2eca06ac5bb009f24ec324400f801e040c5e5879d001e04fc5da810317960924130823904ce178406a827f009d035650d8a1f0aca16ec32480d50fa609ac0db40d583ee0ac40f6851280a305d407d400f987618240e780d518960b140078bcb02a9013e512848b0715003e30481cf1876035462582c504da092413f800f0c12099c0e78c3b01aa312c162826d0a46007413a824904fe09ac51285090716122c50d83c50909003e5128523003a09d4007826700a2287c1b386770abe000402781f704e6177c509877d07ae159449d84ad04d618842c982c11435013e072804f1436122c1c540e586ce00441d381eb07be09e42b28a1b0662188416d8a1d059205cc072405198ba003c13386b7066e287c0288477009206cc012405184f2286c245838a809f013c028818714250b063e981b682e705cc31542798f22159411c81b70fa61f542c98279078e128c50942798d460b2206ac27f144a128417240179086210406a827908d5003e00780170d6d0a8e1518a1a8493040413f824885470604354853482e305c4187427f944a101451140b3816621142a9817084eb320c0fa81ed1916330c64b8ca108021ab465b426783ea286212dc41f03ea330a0e7c1f503da330c30f405580a2015402c8703039d0936302886f0ce908de0c880c70c4500ae0158a1a824f329465d40a9824e0e44054422f87461ab20dfc527000506e66b083050da1059e1f3838a828327c41b940a18f0627bc0dc403d807a286c5098a230142059c13a80c7144a28541058141127615943e98217036d00f60b3862c806b00d401e81be844b37246e583930ce20eda10fc43f05c1082e512849f049108062dd89330339078e3c985bb0a2902865098a2302ce09d42b68a1b018e289450a893b0aca1e5c10585b7095e092410b80a1093e09fa0eec3130a15073651384fd046d07061ff8a2682cf288c29d8a24819b289c4fc886f02cd032e0658539019a0ccc512402982ba00a20ddc5dd1449) (ReplayFast.packedGroup 6 0x3e4241847d03c22f2c5ef8e2104be0c3c025c2190dea067c1a28da7082500c6512804b143a286451381f5005a0af2014c19105120574014803105d5048e50c82b303ce048c51241ff943215b4511406987460cd4034414d8bb2058c28186bd029a117c10d83011c4203c407583fc8097012c50c856d1445015e02b8c3b019103be0778a228097012c51241b19c6a117a025ca13009608cc50f404b94320cec50981b10096287a0d8c233143d018e5118e3503c2100a025cdb30102277c025886f125e286c04b8a1903220a243f78a13122202cc0318e211b3e2ecc1628c8301ee0e441cf8cc5083e067c0d68093047a322c62580c7046e01cc04c856f03fe16ec61d80e91ca60394033806b068a369c6de83d31c6a0a3a025ca13009608cc50f404b9432012c0f386508097284c0258233143d012e0318e211bbe367c5d982c5190603dc1c8839f198a107c0cf81ad012608f450c8a1d018e0a240c8823f1b660f3422580f503620aec1f28a2307b607846458c4b021e2f2c07c8bdf05fa01ac1a28da71b7a0f4c2ec83eb012e03a403383f10742389c1f78e4b075a03c40258e5305e9076671a8e53082503be71a80ee80c7088c512405b80c6016c50f89df03a216cc04c8ae103b108d6179830e844728640c88483071a288a0c5c3db055903b610d8a228043002401040bb94320a2407640818102289c50e835d144a288451383fb046a07ec2418251090e0e2a040c081144228742768471144502065128a1f1446284c50e8a210102032c13184250465015e02b806a81530f346cf84130812369c27a86b9003201a2040c081143a288427684711445023e05d84f6810328845128081144e0fec50e825106ba0b2c0c9824281030a7c5128bb3058a320c07b8391073e288c50f8a1d144209440c5821b04aa367c50d83051ac2352c5d982c5190603dc1e2842b086608f47118a1303d608846ef841d1986107c0cf8c3b084a28545e485770192183472983451b4e10a2010c0f51442120c010813d04a20574276808b090e035c0138351049e023c0408223052a02a40de44299c6a104a212ca21027a0944045802f01ad062e2768a1903ce10a40c5429f853e288c131cd9f17660b1464180f707220e7c661841f1426286450d83051ac2352c1e2842b086608f46458c4b187603940358e53192e367c1a28da7033e287c510821b143607ac6ef8db304c510861d184b2883b28841fa8538853f28945118a2107ea14e2032c657082a11940328bca84c738d47118a2119060f346de844b07a6116c2ec865b1c960a7c1318e270a06059416682d0882b320c32b822f0129104e6d983cd1b7a0f4c204406b992e3284306806b068d05362ec8163029a1af41808e4b07fa03c2079ca2713be134a02ecd611b66287c6aa832b1ad20f34209844b1b4e116c35c8301003201740798069082903be22f80ee86d70c1c1b541db9ac20d1402c41cb9c6a117c51181d3075238840ed80f080b338d45118db300b213d42ec81631b4e36f40e5441b865613d21cac32d072a0ce2199c09d06660e5618285d08397074c2818e210d7a086c0e541db8436106a0e9cdb3143e38d46de83d30bb2196c22f80eb03a5072e22d841c81d738d45118e4b1c9a390c72285271c7211a407541659b3e287428183a11b92372c1cd83f1072a076c03340db8396059406d428f879a0fc40a1828f0805105e729841683a70ea420b413783a604da13ac5ef04e905fe22184f5089605fa20ec3a91c96105e20b80f08803117c20043e19c4e05341f0852f07ff0c041ff441b8b7e0e9a20bc2f5074d10562e0804a81273584219809302a906760ce80dc86d7286c6a5836a88270f346de844b078e116c2ec83010cb603cc72583fc8823067c22184f50813112c2ec840388b6196c200c3011c960ffe07883fd85ea012a0a6c14d08b90fbe0a68e3c87d716a422e43e18b5238f21e9cdc31bb10f366e08446878f37046ec400b801610921e2c00b07f90c0673e8300875b39f420d404b9cfa012a1d4ce7f06010e9e73f804a8107157c47583ac80c30184041432591820c921ccc18907dd02ce0598a1a805f00bc51240bd817a28821cbc3a714390e362b58a2481930c2406440f5891203d2009c05f00250e261e584aa80b301641954309827e0c221c3c7930bc2035209bc1370d850e1602e86b8868b286c6a58344836f24ec0db43778fde19da190c445089638d4190436b9aaa06e46d3435992220a8a16cc05d00d103562ad864d01a90a961828d610c8a027471a8a210436388c73f8d5503720ce415283131b660b620cfcd4b14363584182819e868b35540dc4339865a0e1419c433597c219945ef432b9ac20abc19542a79aae35a415342cd995e1cfc656405d80b6017420c40198032006c166432b8c4e024c171425b88da0902100ca2509420fd41004113861a044c12d417f8bb239fc0bf41c9894206240e443219cfe166a18cc1b3032d0c1e37680568383289c20281c085db019c6d441eb8bde07aa029ca1d10ba014a0f5c9f903d50166157805885d337241cc8dca85c735541908388854b367c1e942758b5e0c1a121ca2507f614da037c06f01ad04ae3f6812a83d721bc18341ab94420a941b5415b85d20dda075c0eb1c4d016631383190689015e12a860c806f0e5c01b405384862872020c2e31906)) (q (ReplayFast.packedGroup 6 0x441b182e1087e103a027ca1d000600c4026ca27080a13741a1836306ca0ca2018ca130006289c0188a1d14360d7402684dd009e01741b08a22809f000c5138a1d06ba19dc50e8081009a000c5138a23043a0d746cf8bb3058a320c07b8391198606b41cf841f012608f40cf8db309ba10141ea83cd001e013a02eca27143e1e445118405014e15240fb8083010a017413a408393ee27c43c881f7080a287c49787ef11ee0b9404c810105561a1c28f851501721a8c2dc8017030e1f54160405d8d460452027c19f068a369c6d98dbd07a6377c2ec8163144e288c2028e5305ca076c0e984371b9238841bf812e809b28740018a2703ea13741ae80a71445000e5128a230062000c4fc87910df6284c026848b0bde12941c6404b843215f4025404d8062000c5098a1b03d6287a025c219063a146408e86ae806b0fd429c40038006288a015c5b10c96013a006c6fb019e21d413c834c8013140c02540039bbe00c40408d9f143a320c5d9839119160b1407b839f1896284c50f8db3001a330c0d6841f012608f40048221192e1e440848e531436067c042812b079a00d461d80e500d60d146d38dbd07a601342ec816300ba30ec0408031143e1e445098a1b010a04ac01a83051a96325c6d98d9f190600ac1c3808301d2108c03380030ca9020e6b08c4b1766284c19a8523070e2f2c07f402b810200c450f87911426286c042812b006a1bec6d98d9f04f60fe41f8806701d215942f0827f03a224ec2518db3143e09ec06e83f90fa60fc401580e900cd017671483ef01dd002650f8a1d1426042450f8a13046600c43c88ddf143e36cc006805d0102394c6cf8bb3058a320c07b8391073e330c20f819f035a024c11e8c8b189630ec07280f907960e342418e210012149c2848307068a369c71a84128013287c50e8ddf1b66003402e808b027a312c5d98c3b01ca00246cf82c5190603dc1c8839f1986107c0cf80f51916021c07580c514ca05bc1d883b51c6a020a084c48b077608cc1c68677032606340b740f9943e277c0188a1314360214040812b040a03e402a8687030e04142dc80af0e5503e650f800d18962ecc61d80e5143a377c6d9805d011604f40048d9f058a320c07b8391073e330c20f819f01ea322c04380eb018a29940b783b1076a38d404140eb99062ecc1c88c8b1b3e287c6d9800d19860b1407b839f083e067c6ef805d189630ec0728087143a022c00480f5047e0f6c71a8082810f13d41e3827b1b7a148c1b5408398962ecc0728e531b3e0b1464180f7072206b41cf841f012608f40cf83cd0062020450e8c8b010636f46d38345060e317462f81df003a0794014840914620e3471084e508a6121c0d082dc81072ecc16280f7072206b41cf841f012608f40cf83cd0bb2058c6258a130096140c1d08dc91b960e6c034827b07e2235c08e838700ce2f2c04a405d8062284c50d8085010204ac7298d9f17660b1464180f70722330c0d6839f083e024c11e819f079a322c6258c970f2200d461d80e500d60d146d38dbd07a617640b1804d1c6a012a026cc8302ca0b44281404b80861af471080ed0801010e71383ef036203ac1ff400d943e00c450e8a13007a00340fa835d080a0a6427c84f30466064407a8042801b287c509800d0465010e0ba83ed0542055c1c7400d9ca600c450f803d1bbe02046cf8a1d1ac2320c5d9839119160b1407b839f078a312c509800d03ee09c40f38c970f22277c650823f071a0f8c1ed80f50ada120c23e8a1b1a96388412f8305010a04ac2158c3b043210cc072819f047a010c6d983cd0906388423e8c97143e27d44f78e35005201340ef86af0dea0d146d38dbd08260f4c12c82250299010e13c8393093211b413f86890cc20d545e580871c6a254c1d98e450dea0172014c4831c420784150840905d213d2006ce530062287c01e8ddf1b3e28746b08c8317660e4464582c501ee0e7c1e28c4b032203d419d828102ea08dc2b68c9702120aec50d8d4b13be3284182842b086608f461d80e5005238840068605153638d411f811f071a062c087809908fa07845e583b304be012a006c0810062287c19d803d05020424509856d143602140958035046e30ec6418bb30722322c64b8ca113be0aec0c88175058a03dc1cf800d03a21a241e18087115222b471a81810086083a006c0810062287c19d803d05020424509856d143602140958035143a003411b80291c4230ec6418bb30722322c64b8ca1057606440ba80f51ca60b1407b839f019e27d44f780831c6a010a041ca1f1c6a312c5d980e51b3e0b1407b8391073e0f146a5842b1ac2286c1828433047a322c64b8ca113be36cc6ef8a1d142603e44bc8ab7010624a42fc829b06220ed4059821903c209ec208408398962ecc07282c501ee0e441cf83c51a9610ac6b08a1b060a10cc11e8c8b192e328450f89df1bbe284c04c81a3066a148c06a80b30d5e2f2c041831d024a0f6c0cf834503c2369c0ec40f99b3e0b1407b83c51a9610ac6b08a1b060a10cc11e8c971b66287c6ef8a1d01f224ec57085f9179606d41da827b03c2110c20484f5033e086418e8519076500d602a86870b6a0362014c191051213b42418035005103e60a98a1e8087367c16280f7078a352c2158d6114360c14219823d143a03d47298ddf06ee08fc1c68043021e) (q (ReplayFast.packedGroup 6 0x50c00985fd13b203ec1ae863b02d60f441ac83710d0e210400b870101721d6c08240138026286c48e87ef0166119464b8db3144e320c27080830a12149c10e86af08b6367437a83a9068a08b420b4011944e10140188e531c6a36cc2218c971942320c6ef801d1bbe394c513840509b2120c0088a27080a01ac29c8cc28023076c6ce835d0cee00441c08282803b38840bf8e43003a076c6ce835d01f610dc17240319a9635843228a1b060a289c0cf832d1b3a0d1400782bc8057288c0038c8317660e446458c4b144a00cc2b68cc3005601ac61d80e48057288c0038a25005600c40268d9c806300ac6b08bb3058a320c07b8391073e107c15781ad01260ccc7298a130006001c0108a1f144a00cc64b8a23144e1014119831318960cac22280351bbe00c410e890b125e21641728db300260e0c07d82ef049638d427a8e21086e01840a18e431876164c22d80e507521abc07883a705ea392c32d81611b7a369c15380e9070e019201acbb3058a320c07b8391073e107c195802b1ac20abc0d680930666289450f8a23000e000c1898e53144e10140188db305ca0e0c07d8e351c4210dc721817e8057284c0018007143e2894019848b1446289c202879103ee07d40fd81f9150a0f24172838d0652045408081930a3e00d43c885e1127600ac1c385bb01ba011403f803f0a9100d601a851f080a377c018892f10b223ec2a480990a5900d601a8d9d081e05a410f40359ac2394c5d982c5190603dc1c8839f083e008450f8003000e28940198313055e06b404983331b66110c02c80e9054d00ce5118a27080a07b4018812c803b320c00e86af0dea14642be85948063122c0194021944a288c0038a2714420fec26c862509060046513837d071610dc31d83d4800f000c5098011144a1e440188a1b010a287c42e8269046607ac5118021080a00d44dd812b08da12640c3859f00aa1a244fa8105006e0d7400340379436013c4dd885d123a141c36c807c806b09a45128a21000212643c88a1b030e1a2408280e314461014119891d010a1bec03880bd005e02ac0d380b9035202dc01a817904d2126442e879105ae124c04489f513de0c9426682510d6e0cdc0374021942600440188a1b143e000c1348a2313be217404286fb0f22289407c8a2107ea00842b285e1070e16ec49d802b09f61a1c3958483007602bc080829d020900860018011142600c450d8085143e09a407c8020800f289417286770702001a010ca25144628841fa8021006b0644241838a804300c450d83051ac22ecc1628c8301ee0e441cf83c51a9610ac2198cc3083e191404e8a130022287c0018a231442086c0f58ddf0466394c5128c8b189630ec0728057068a0e5403d8035004200da03dca211446086c0f58ddf1b3a369c01a404f93de0dca018ca230ada287c50980030022289437d885d13be029c03d80ff137608cc3c88a23080a188408a89f90b92180c245838d0c7619dc2af833f0b262ecc1628c8301ee0e4466181ad073e107c0498d9d047a377c172849d092e064c154832f17960c4c7298d611916312c61d800701ca0c7c18d80571a9a35d41958d55088a35a471a804f1b4e16642ec81631b6636f428186bd01de0fe41f880310d3607b427e809505aa133c09840ff944a2884312801509b202d41218487144618ec0fd8437052d029e3c885650bc20e1c2dd893b005613ec343872b091600ec05783890ae501ee03d856d144501ee5d982c5190603dc1c88cc3035a0e7c20f8093144a122c50f89df1426000c008826910ba0c4c3c88d611916312c61d80e500ae0abc19980a71376288c1ec80cf048218bc08489ef07ce129c4a1894508da0b9423a82270ac6080c36286c90ef60c94266811b008a1c6c03d40f99376096a053ca250df61e445108a2307ea08246ce832b088a029a02bcbcb068e015c5f08bdf0252171408e40eb8256061a056cddf066210246ce841a81570c2c51284830c760e32053ca2514420fd410d8e231ca6188408a89f91bbe38d42048db309e901f64dd8a1b010a24743e484cd00fa081c17b897300aa08342a98506814b0e6c1e04011944a000c50c8a130022288c0c8856d0103286c48e855304760e32008c003002202045098a19032226ec0888a230ada0e3450d848d090624743e483cf00fa0a2c05684cc8103020451240a3866a08ba043ca21090204a41d18239035502065118a21090628640c8838c809f3584027405f82ee028a008c0111449013e15386b904ce025201bc0e905d900d67118a21143e36cc189844309ea36f422585d90a060f82018cbb301ca325c64186af1ac2284c09082cd0a32106434d82df00be1052008ca1f142608cc511809703fe28640638a130006286c48e8a1f10ba277c1dc8011125e1fbc01887c9137604ac0598035098202ec0918191051208dc34381f300e6091c0eb80a501560f441a44031943200d4510402994420fd427682fd02520e8c24180368023287c4ef8a19018e36cc001831314360c145d982c5190603dc1c88cc5035a0e7c20f80931ac2352c322809d088621746458c4b1bbe00c44dd8e531876064407a823707ca03941148357057638d40b3823f07b600a4091806b002100c65108035143100461a2832c800728945098003143e08ca001ca230006289c2028a1d0062013c0fd82e50652) (ReplayFast.packedGroup 6 0x4c5108a2307ea086c71a8001144e00d47298071143601741828d611c46377c6a58bb3058a284c241820107220c341e280a5198602840a28bcb086600a4277841f0c8a02740538a23003228840458070814f170c6aa8020811704f404540a594460064510848307ea06441c540a18dde038449d856507ae0b1c14e87d50fda12a2016c6f50059025600c8a210906288c1fa8001144e00d400986ef14261e44035838a8117022c04140718032004c50d8035142601745108001144e287c036c4830efa28542f0879714460fd41cc806d020204cc14e820280db28542b287970bc2038449d81b70fa61f5424c806c80bb00645108a230097127c1fa82e48087031c11f401b936e25d405040199446284c0008035143e289c50d8085014601f450e8a13143600d450f8001144e1bec4ef8095010e000c038804b179603d41828d611a962ecc1628c3b027e0c341e28c83073e10ac2198cc3083e191404e82011c4212840c48e531b66377c1bc825d06ea071c1c683a5003602241f183db1b3e097c31383cd0896026464b8005068a369c6de80190086195c02e85028147289c13480f88133022c0b682bf0be2065c02381b30391012e3c885bb075e12840c48375071a0e9400d810f020e04340e4804b0631021e513849f00be0b9450e83e7010d02565098233143d0226513808793760902010cdb3143e06e4010408387ea00bc241815d09da0b9406b816f081a10e416e4075942a03843cb85e1137a1bbc095856501d60b1c02a867f032205240b980be80e300f415c828080bf0f7c24f801a809b287442e89bb00bd006e11f82e5018203142f840099b3e0d146d3805900ae17640b1804d00ae112c6d98a1f1a9635541a28da700b236f403885d9003600840df800880e301642ec8db31b7a015c2258a1f00420294004406f861e04e2026ce2101da01ba00ccdbd1c420134021869b0032140a021c0591b7a010a037c6bd080100a65d98c4b00520192016c6451b3e3554171802c808717640214035943e28642f2803480c3288c5128191041501367108a211b5201646de85d90086140c17d805a806b02ec512402d9ad200d2000c04d000200b40418a1f01a602ac511404d94362884509802d143e0344000808301a62894511804d049100e650989110efa28742d0885900ea01c40cd40019446286c0168061010628940438a1f0072284c04a818f07f61df404c80fd06ba00044ce89f9011213e424c813b0466061c065866707da120c0c8806f02be05d40de4039812a021c5128061133e286c01683fb1446027c1ae84d70a6601840438083012a00b45128a1f0ea6284c2f387630002089c2f5899d00721c2c333409f9426287403881348133284c50e80530b42247403a4095810e28941fd8483067a18ec14340899426286c0168083144a021c044807d143d022650d865f01a2287a043ca23143e021c041802d1442284c50d807d0439021e50d802d1442284c0688a1e809b28840268a2306ba0d82041c083012e2892041ca13143e08ca037c3bd05220c9a030ca23143e01bc01680611426286c03e8a21144a120c1fb86ef0f2201ac1c5407d825602141b681d10d02061a030ca2300c213f450c806f143600b45128405032207f45128a13143a01342d0891d05b6270451081cf07d10186511806100fa289203fc5b30e6209f203eca19080a0644241838a80a7287448e805280c32894037802d0dd2286c5098a21009a06bc1ae8061097617f414c4061944a01f45098a1b005a01bc51081af00c201ec50f407d812e285203dc5650dd2277c070893b0256130c008850505a603540d1404d943a1684026406f944a01bc1fd82430c760cf2037ca13143600b45108a1f01a20874511406b83220f2c08a406597660e44509815b0d622f845ef81290cc60472030c4e314450176034830e80b70fcc1a540598b560f4a02bcdb3079900b6511802d144a138c202825d0005013e17882a2809b287416d839680970304173402d943228940c8802d1446082c1308006807f285449984b68077277c0e8805b033900ce3c880850071004e0098a2304022882011cbcb142a2ecc1628c8301ee284c1cf8127006604dc166866e803f007c01180da807303642e686890171006600c82d8806f037c0e8403580420e140544033858a320c07b839f024e108409b403199062f2c0818c8b192e32845d982c501ee0e7c50a8a1304320c74051830e800b320c5e581031916328450a8bb30062183418a800509660e8c18740318206322c5d98a131942183418a82cd046900ae07b83c4803b28841fa848102520cd41d180870356046c00e4025818e0f7c11f402186720f34204841303ba13d200eca1d01ce0bfc0bb869c802728940038a2314420fd424f82e480231bfc13f40079426287c1198003000e289c04b8a248007312c5d98a13000600840158c3b01ca0b1464180f707220e7c1e28d4b0856358450d830508661f2448e8007144e322c50f83130f2208cc5118a25080a36cc0088a23144e10141198a1b0f9224740f6834102fa04f40bd81cd058618ec1b3836903820cdc13283dd042e083401c8553004a05dc2b386870d8e027c0584011992e32840258645013a110c71a8e53006213d400885ef125e21643f7814105f227dc0098a27080a1364241838d0a7218ec02e40139c42)))) (q (q (ReplayFast.packedGroup 6 0x10141ae807d048a10fc20686b6801f00a42e182a5133a1c2c3334009943600141828d4b00060c5c5d982c5192e002c00f8a13002e287c00d8a23080a0e4418680410856000408981551ac2191404e82e506ba394c3f787ed0f22034c3be81f71442388403e8021004600241e5813b044e1a2415b855d0049002600d8a131436001400b8a1f0006034c3c8801f144600045d982c5062e101412e839102260c146a58c9700160c34020842b02aa3584322809d1442388403e81f706ba00840118cc31896394c3f78ddf004a0cd41c3852301022f2c6cf8c3b001e067c03c834500ce369c00440259bbe352c13d856f001e35541a283390641008e0fa8000803f007c2418587143600140018a13000207dc00b8a1f0036288c00f840506ba135c2a4807f01a6120c3c882330efa094c24a8571023d007e00d8a23080a005c5098a1b000a287c3c882330006034c1ae877d000207dc510807d0042286c00f828d07a2065424a8547023e094a010c7310b66014200fc023009d006e50f8a13000600040fb8a1b144e007c00d8a24803f2874068891d01e62884512828507ce120c10a82130755006e50d8005060a3584001831717660b1464b800b1a96006c66181450866284c5138e531c6a005c50f8a2300fa28841fa80d30436388c11981eb1bbe30ec2418159027e0284164830d00822f2c184841f0b8619146aa809d0041006e5138017143e286c5098a23000601f451083f50a71005e0008a1903ea286400081e71446000c00081f7143e005c07983e71426289c42e8a190466031c512819103ee286c10880730a72095c510858b010205da00cc48307ea0eaa00bca19002e079c00040179432005c5108a250322120c1c68a22802f367c50d8005060a35846628d4b192e2ecc1628003062e002c0a28433047a289c50f89df1432005c0638a1d000207dc5098a250322288c03f801b1796007c1c8830d0082107c0cf80570032009c6d383450b86056c03480910049009e0028d9f198a2ecc1628391061a010420f819f143a016450d83051ac2352c64b8003062e002c0a28433047a015c5138a1f002e00040fb89df00fe284c0128a22803307dc00c40259432031c512819107ca394c0f881f301ea08a404182bb1c420e340a1848d0046377c02185d907b6018a011ca1b0fde0d6200fc185002d006e3ce825700f5006612b821100e5005e5098a1f0465001600284e3144500160028a250096288a002c005143e000c50d8017029e284c51080a2802f287c50c8005000600040fb8a250322005c1358a22802f28940c8803501e50016512800509c6288a002c0051442012c5114005800a288c50f849f144e000c4de800103ee0b941f3818313bd00165118a1f143a289c24f80051426286c001804b05ca017c1f38074800b289c50e8a19144600040f38025142a07cc5098a1b000607dc50f8191093e05cc181879d137a038413f81470e16152c06f85f100c1000e50f8013002e00141ec8a2309c6000c512818904c100165118005002e0046512840509c60974001400980b2015c2ec81631c6a016c35e81ca800b38d450980170026286c01180850146367c00081f7144e006461d8cc3000608cc511800d143a007c64b8011000a0d146d38bcb17660b1464180f7027e0e7c20f819f1a963584322802b028a0c14219823d0402388472989f50036377c20980091c8639141ce825900ce25bc233815100dd00463c889df0bc216ec11585651276004408c81e305620744360808e803f07a400f4023802e004c5128023010e288a011ca130465007e512818904ba0dd404c838c8033005c00980011436284c0fa81e7144e1e4400c868700aa16d40754019942600040fa80170026079c50d8019010a028c6cf8d61060a352c5d982c5190600ac0018c9703ee289c139827104de08cc0f88a25143a07cc08f801f0f2216ec1bd8387002200ea00fc023085610cc11e8bcb00860f6c1f18db3144612bc2f88027008e101c0cb834f1c420e342508e531bbe0de407a801f0366097c16481c9187610d40648031061e390c71a802c8033079c0f9827104e607d40fb80190c0e287401a80888033289c4ef8a1b142a17843c985bb06f6289400880771446013410585f1006e006201aca2307ce082a00bc013000207dc5098a1903ea079c01f8a25002e00d4003401780ba00040fb8013143207d401f81f314262a0c51389df10de28944978a23093e012450c8a25144e26dc578835313e6064400b404983060f9c1724017944a127c50d87ef1432031c488820b02e617c402480c30a7a05c400b8827048e0234343835880bb00040fb8a1903ea289c0f389df007e21bc5098a150bc61e7449985bb038500fe509803f000228640fa8a2713be004c0fb8a1b1426289402e80c707be093401281c5143a0e5c4dd87c90b2e288c1ab846d093e0f9c2a782b5041901765098232807f001c1198427144900d62138a271446286c50a85e30fde28940cc84a1095e14ec0b985f70a0200fc1ac4019847e17dc13b400180022892004cd9f00b60022000ca13006a00640008a27143607ac50f40198002289c01a809513de27d450d8a130032004c5108a2300e2017450f40718402287c50e85a1144e270448e8791010a1bbc3be826901e621742bf85810d461a2404d8105022e02dc192405d8032) (ReplayFast.packedGroup 4 0x284c511800b144e1df40008a250036122c1c686a70042250c4a282270275008600f8a1f0016289c3778a1d01e5007e0008019001e288c1dd867706b60d7c512848b090e0e3200dc0010ada288a00cca251426002c51386ef143e0004066862d03a9005e51283f508f5003e5098a15144e002c3be86ef1446003c001ca25142600042b086a70005003e2b680008017000450c856d1445002619183be800b1814437810a8007122c1c64001800200240f68a251446289c50f80030002286c509800f002e000c50d800b1426001450f8a2700da288c0458008801f2874068891d14420a1410a82130031002e00b80031436284c50f8a27144201f2004ca1f0006005c069800f1426286c0028a1f0036000c00480d1143a0c4c6ce831717660b1464b800b0002007c5128a1b143e284c001800901a2288450e801b10ba027a00fca211446086c71a8ddf1ca6388c50d83051ac2352c16283b719860e440a281130866067c11e8db302fd003e5128a1b143e284c001800901a2288400d80170bde00e2004ca25000a286c00f8e530fde377c3f680171426287c00d87910466000c18b8bb3058a325c005877d000207dc6a58a23080a09741728391061a0104089842b02aa00242418243076e00bc24a806b19860f5c09d8bcb0bce089c019800f1436)) (q (ReplayFast.packedGroup 3 0x289420280010c421e4450e8a130022122c17285a10efa0e340e785710c76184a002c2cf0089000e0058a1f1426000c50a85e1097d000e0058a27000a27e40018a1f1446000451280130462021c00340058016289c0018013000a28744dd8a1f10ba0a4a002c0030026002c50f8a270002284c067800d007a0012001cbb3058a000451180190042288400b8391061a0f146258a2507ea06ec240840b0436388c0058a270dde284c3be801b00062f2c00f8a1d1382168450f885d062636746618e53001e38d401782a91b6630ec072806509de107c0a58093047a110c056801d06de31742918509034a05dc02980088043) (q (ReplayFast.packedGroup 2 0x28940018001091609b2002c005144a025c00140059446000c000800b143a001416d86fb13760022002ca1f1446000c5128405000218843c88a1d1426004424582e50b421b8c3be89cf071a15c431d861301f6073c27e8ae70009002e51080b509b2289420280150c4a0aa401784370d6e0b52004ca230006) (ReplayFast.packedGroup 1 0x142600041198a1e80030004511800b144600042b680090006288c00084e3000e001451285c9080a284c31081ee801715b450c40099446))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000008000008090000000000004000000084004000020200010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000008000008090000000000004000000084004000020200010000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000008000008090000000000004000000084004000020200010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 45, 53, 74, 86, 91, 122, 172, 175, 183, 207, 230, 234] 0x44000008000008090000000000004000000084004000020200010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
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

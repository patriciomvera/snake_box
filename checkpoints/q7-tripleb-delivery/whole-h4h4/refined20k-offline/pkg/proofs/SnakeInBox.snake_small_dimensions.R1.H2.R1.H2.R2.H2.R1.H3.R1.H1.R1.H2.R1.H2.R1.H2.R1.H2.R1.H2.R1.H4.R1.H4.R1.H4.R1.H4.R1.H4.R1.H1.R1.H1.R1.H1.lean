import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1408d0)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ea3cc728d5))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x14622c41803) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1696cb594)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1d61ec3686b) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x14f69728c)) (leaf 0x1722dc598a7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x5b036))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1be36c4d85b)) (.fork (leaf 0x16626c49883) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d636c668cb)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xae15429813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x11ee36270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x144e82286)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xfa1742d84d) (leaf 0x2023e4748b9))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ee35c4b857)) (.fork (leaf 0x15e2444788b) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x17d6f32a6)) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1be2844f81f) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x15deb4566)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x110197) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021e434839) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1722a453889) (leaf 0x12d653278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 39 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 52 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 45 4 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 42 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 58 5 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 49 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x13ee76282)) (leaf 0x1de2fc578ab)) (.fork (leaf 0x1b61742d81b) (leaf 0x1fe3dc798e7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19626c45883) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x172ede2a0)) (leaf 0x19631c61883)) (.fork (leaf 0xfa1b43584d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1d239c718c7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x156ea6290)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1c61cc35863) (leaf 0x15222414809))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1c23746d89d)) (.fork (leaf 0x10f195) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21dc39857) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xba15429815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ca2b452825) (leaf 0x125e44486)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14968b514)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23646a8c9)) (.fork (leaf 0x12223c46889) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1887092ac)) (leaf 0x1a232463889)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xc214427811) (leaf 0x10e1e9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x14c8e8)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023846f8dd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1a233c48851)) (.fork (leaf 0xf61ac2d83b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1d62ec568ab) (leaf 0x13466127c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 40 6 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 55 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 47 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 43 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 61 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x13be70280)) (leaf 0x1622bc5388f)) (.fork (leaf 0x1b21842c857) (leaf 0x1ea3946a8b5))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea35469895)) (.fork (leaf 0x19224444809) (leaf 0xd65a5348)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x14f8ee)) (leaf 0x118a2f)) (.fork (leaf 0x1d61ac3184b) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3a472865)) (.fork (leaf 0x17a2844e895) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x152e9e28e)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xe619431843) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1aa2d44a893) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d636c658c3)) (.fork (leaf 0xea1cc32835) (leaf 0x11b806))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15a2a4528a3) (leaf 0x122e3e272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x144858)) (leaf 0x1822c456891)) (.fork (leaf 0xfa1742a81d) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1c23646b859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x15587a)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1021c437831) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1be27c4781f) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x160eba572)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ce1a433827) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1b22644a889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xfe1ec3985b) (leaf 0xc758730c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13165b27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 39 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(pinD h 54 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 46 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 50 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x141e7c284)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ee39c6b8b7))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1b235c63857)) (.fork (leaf 0x19a2b44688b) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1776e75cc)) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc2782f) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ce38c638a7)) (.fork (leaf 0x17e2844f897) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x15a6ad292)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ca1a432825) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1be3446788f)) (.fork (leaf 0xee1cc2b837) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x12964b276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x14c691520)) (leaf 0x1e62dc59893)) (.fork (leaf 0xfe17c2b81f) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1a228448889) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2b5)) (leaf 0x1d236464889)) (.fork (leaf 0x1e61ec39833) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1822844e899) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x165ec4586)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xf21a432849) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1d6394718c3)) (.fork (leaf 0x17627c4d893) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ae35469893)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1e638c59873)) (.fork (leaf 0x1d62ec558a3) (leaf 0x136e664ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 41 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 56 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 48 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(prev h 44 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(start h 2 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(prev h 51 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x13ae6e280)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xb215c2a819) (leaf 0x1f23d46a8b5))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e635c69893)) (.fork (leaf 0x18628c41803) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x16bed029c)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61ec3786b) (leaf 0x20238440861))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x17a2744d895) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x150e9a28c)) (leaf 0x1ee2dc59837)) (.fork (leaf 0xce19431823) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f636c6985b)) (.fork (leaf 0x16a2644a893) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1d633c658c3)) (.fork (leaf 0xf21d439835) (leaf 0xb5563234))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1c629451883) (leaf 0x1398c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x145e84286)) (leaf 0x1822c457891)) (.fork (leaf 0xc21742681d) (leaf 0x1fa3ec758db))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1548f8)) (leaf 0x1ce33c648c7)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1d239c728c9)) (.fork (leaf 0x13e26c4781f) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x15eeb656a)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xde1a433827) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1722644b889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1d22a452889) (leaf 0x12f65727a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 39 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 53 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 45 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 42 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 49 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1428d4)) (leaf 0x1de2fc5788f)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x15a2444688b) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1766e55c8)) (leaf 0x1c634c61883)) (.fork (leaf 0xe21bc35867) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1498e2)) (leaf 0x1822e45b839)) (.fork (leaf 0xda19431825) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x10413f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16e27c4c897) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1dc39857) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13b846)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x14b68f28a)) (leaf 0x1762dc598a3)) (.fork (leaf 0xbe16c2781f) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1b23544c859)) (.fork (leaf 0x14224446889) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x18bf102ae)) (leaf 0x1b232462889)) (.fork (leaf 0xf61cc31853) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1f63b47586b)) (.fork (leaf 0x1c22844f89d) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x164ec2582)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xd219c32829) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e639c728e3)) (.fork (leaf 0x1762744d88b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1a233448851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1f63cc69873)) (.fork (leaf 0x1762bc5588b) (leaf 0x13f84e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(prev h 56 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 44 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 62 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(prev h 51 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x13d673282)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1b21e42c857) (leaf 0x1f23dc798e7))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x11e23445883) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1706d929e)) (leaf 0x18e31461883)) (.fork (leaf 0xe21b435865) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da39452865)) (.fork (leaf 0x1ba2744681d) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x148860)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xe619c31843) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1aa2d44e895) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1a23346588d)) (.fork (leaf 0xfa1d432855) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1e23b4728ad)) (.fork (leaf 0x16a2b4548a5) (leaf 0x124e42274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x148689510)) (leaf 0x16e2d459893)) (.fork (leaf 0xc217c2d857) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1b235c4c859)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1857032aa)) (leaf 0x10d1c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f23a473869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x161ebc576)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61cc3583b) (leaf 0x120890))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x1ea3cc71873)) (.fork (leaf 0x15e2b45582b) (leaf 0x13365f27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 40 3 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 54 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 43 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 60 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 50 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x142e7e284)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xc21742d81d) (leaf 0x2023e47b8e9))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1be35c63857)) (.fork (leaf 0x19a2b44e88d) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x17a6ed2a4)) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1be2844f88f) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x15ceb2294)) (leaf 0x1722d454839)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fa3746a89d)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de37c678cb)) (.fork (leaf 0xee19c2b837) (leaf 0x11e88c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13c8c8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x14d693524)) (leaf 0x1ea2d459835)) (.fork (leaf 0x1021842f851) (leaf 0x7))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1be36c698cb)) (.fork (leaf 0x16625449883) (leaf 0x1298a2)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2bd)) (leaf 0x1d633c668cb)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1c22844e891) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1686c9590)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21a432829) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1b635469853)) (.fork (leaf 0x2022043f841) (leaf 0xd159b244))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x137e684ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 41 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 57 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 49 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 44 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(start h 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(prev h 52 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x13a66d280)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xb215c2a849) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1b635c69853)) (.fork (leaf 0x14624c41803) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x14e8ec)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61b43582b) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1422744d88d) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x14fe9828c)) (leaf 0x1ee2fc5b8b3)) (.fork (leaf 0xe619c32863) (leaf 0x6704e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1b634c6585b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d63346588b)) (.fork (leaf 0xf21d439865) (leaf 0xb4561234))) (.fork (.fork (leaf 0xb615429843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14e29451883) (leaf 0x11fe38270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x145683286)) (leaf 0x1822c4578a9)) (.fork (leaf 0xfa1742d81d) (leaf 0x1fa3ec798eb))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15e27c4888f) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x17e6f52a6)) (leaf 0x10f1c5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x17e27c4d897) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x15e6b5568)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xee1bc34867) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13225c4a889) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be33c4784f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1de39c6786f)) (.fork (leaf 0x1622a452889) (leaf 0x13d84a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 39 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 45 5 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 42 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 58 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 49 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x13f6774ec)) (leaf 0x15e2ac4782f)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1ee3cc738d7))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x173ee02a0)) (leaf 0x1a632c61883)) (.fork (leaf 0xfa1b43284d) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1d239c71867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x157ea8290)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xd219431845) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16e2644b893) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21dc2b837) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1181ed)) (.fork (leaf 0x1171a5) (leaf 0x126e46274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x149e8c516)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x10ea1b))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23646a899)) (.fork (leaf 0x16224447889) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0x15787e)) (leaf 0x1d232463889)) (.fork (leaf 0x1e61dc39863) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1da3ac718cb)) (.fork (leaf 0x14227c4e891) (leaf 0x117e2844e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1646c1580)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xf21a433865) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1762744d893) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1e2344668c9)) (.fork (leaf 0x104a07) (leaf 0x121812))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762bc558a3) (leaf 0x134e6227c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(prev h 40 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 55 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 47 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(prev h 43 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(conC h 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(prev h 51 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x141852)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1b21642b849) (leaf 0x3e83f07c0f51e43905a074))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x19226444809) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x16f6d729e)) (leaf 0x202304588a1)) (.fork (leaf 0x1d61ec3584b) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1d239452865)) (.fork (leaf 0x1ba2844e88d) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x153ea028e)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xe61ac33863) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1aa2744c895) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1d636c6584b)) (.fork (leaf 0xea1cc2a835) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13a844)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x147e88288)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f23646b899)) (.fork (leaf 0x19e27c4780f) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x184f022aa)) (leaf 0x1ce33c63847)) (.fork (leaf 0xf61dc3a873) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1616bb574)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ce1dc33863) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22844c889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1ec3583b) (leaf 0xc8589310))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1f63d4798b3)) (.fork (leaf 0x15e2b45588b) (leaf 0x13e8cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(low h 122 [121, 124, 126, 114, 90, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 54 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 46 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 43 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 60 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 50 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14267d284)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xc21742d855) (leaf 0x1ee35c5b877))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1b235c4b857)) (.fork (leaf 0x19a2744888d) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1528f4)) (leaf 0x19a31461845)) (.fork (leaf 0xde1ac3384f) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1de39c638a7)) (.fork (leaf 0x14227c4b81f) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x15b6af292)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ca19422825) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de3446788f)) (.fork (leaf 0xfe1dc33857) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1de3ac738af)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x12a64d276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x14ce92522)) (leaf 0x1e62ec59893)) (.fork (leaf 0xfe17c2781f) (leaf 0x5))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63746d89b)) (.fork (leaf 0x340580a012223846010) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2b9)) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61cc29833) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1422744c821) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x167ec829a)) (leaf 0x1822fc5789f)) (.fork (leaf 0x1d21e434865) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e6394718c3)) (.fork (leaf 0x17627c4d88b) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2022043f879) (leaf 0x122894))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1622b45288d) (leaf 0x1376674cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 41 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 1 (by decide)),(pinD h 57 1 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 48 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 44 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(start h 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(inc h 52 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x13b66f280)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0xc21642b849) (leaf 0x1fa3d4728b5))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1e636c69893)) (.fork (leaf 0x13224444809) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x16ced229c)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1da39471865)) (.fork (leaf 0x17a2744d81d) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1478de)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xd619431843) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1b632c4d85b)) (.fork (leaf 0x16a2744a893) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1d439835) (leaf 0xb6565234))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c62cc51883) (leaf 0x121e3c272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x146685286)) (leaf 0x1822c4568a9)) (.fork (leaf 0xba1542681d) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e27c4788b) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1816fb2a8)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021c437869) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1d239c72869)) (.fork (leaf 0x1be2fc4f897) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1606b9296)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1dc34867) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1422644a889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1ec3583b) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x2023c4768e9)) (.fork (leaf 0x1d22e454889) (leaf 0x13065927a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 39 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 53 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 42 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 59 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 50 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x14167b284)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1fe3dc738b7))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1be3646b8c7)) (.fork (leaf 0x15a2744688b) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x176ee65ca)) (leaf 0x19a324628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x1d239c638a7)) (.fork (leaf 0x17e2844f89b) (leaf 0x10e615428))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x159eac292)) (leaf 0x1722dc54839)) (.fork (leaf 0xda1a432825) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1a233c6388f)) (.fork (leaf 0xee1cc33857) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1e23bc738af)) (.fork (leaf 0x16e2bc548a7) (leaf 0x128649276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14be9051e)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xbe15c2781f) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1a224446889) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x18ff1862e)) (leaf 0x1b234464889)) (.fork (leaf 0xf61cc29833) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1822844f899) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1656c3584)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe21a432849) (leaf 0xba15426845))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ce394718a3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021fc3783f) (leaf 0xce595242))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1e638c698b3)) (.fork (leaf 0x1d62bc5588b) (leaf 0x13666527e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 41 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 56 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 48 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(prev h 44 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 63 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(prev h 51 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x13de744e6)) (leaf 0x17e2bc558a7)) (.fork (leaf 0x1b21842c855) (leaf 0x1f23dc738d7))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3544a855)) (.fork (leaf 0x13623c45883) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1508f0)) (leaf 0x1a631461883)) (.fork (leaf 0xfa1b435865) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x155ea4290)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xe61ac31843) (leaf 0x12222408809))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x19a32c4684d)) (.fork (leaf 0xea1942a835) (leaf 0xba56d236))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15a2a452825) (leaf 0x125643484)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x148e8a512)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc217c2b84f) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1c23646a899)) (.fork (leaf 0x11218f) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x15687c)) (leaf 0x1181c7)) (.fork (leaf 0xf61dc39863) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1d239c54869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1626bd578)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1ce1dc33847) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1101df)) (.fork (leaf 0x13e2744d88b) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1a233c66851)) (.fork (leaf 0x1f61ec3985b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1d62b4558a3) (leaf 0x133e6027c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 40 4 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 47 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(prev h 43 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 61 0 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(prev h 50 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1438d6)) (leaf 0x1822c4578ad)) (.fork (leaf 0xfa1742d855) (leaf 0x2023e47a8e9))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1be35c4b857)) (.fork (leaf 0x19a2744680d) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x153876)) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac2782f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xde14427847) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x15d6b3564)) (leaf 0x1f22e45a839)) (.fork (leaf 0x390360680ca18822024) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de33c6588f)) (.fork (leaf 0x106a0b) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1de3ac5786f)) (.fork (leaf 0x15229c52889) (leaf 0x12c651278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1468dc)) (leaf 0x1ea2d452835)) (.fork (leaf 0x1021842e821) (leaf 0x4f01e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f637c6d89b)) (.fork (leaf 0x13625c49883) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x63e)) (leaf 0x1b6334658c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xae15429843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1822844e821) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x168eca592)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1b627c4d81b) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e635469893)) (.fork (leaf 0x20220438861) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1386694d0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 49 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(finish h)⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 52 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x139e6c280)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0xc21642b855) (leaf 0x1ea3cc728b5))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1b635c69893)) (.fork (leaf 0x18622c41803) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x14e86c)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61b43584b) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e639c718a3)) (.fork (leaf 0x1422744d895) (leaf 0x10760740c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14f69752c)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xd619c32863) (leaf 0x6604c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1b634c6589b)) (.fork (leaf 0x1a62cc49883) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b63346588b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11a804))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1101a1) (leaf 0x11f637270)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x144e82502)) (leaf 0x1622bc56831)) (.fork (leaf 0xba16c2681d) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e2444788b) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x17def42a6)) (leaf 0x10e1c5)) (.fork (leaf 0xde19c2782f) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x13e26c4b88f) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x15e6b5294)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1c237c6d89f)) (.fork (leaf 0x117197) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021e42c839) (leaf 0xc4581300))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1de39c678af)) (.fork (leaf 0x1d22a453889) (leaf 0x12de54278)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 39 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 45 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 42 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 58 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 49 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x13f677282)) (leaf 0x1de2bc5588f)) (.fork (leaf 0x1b617c2d853) (leaf 0x1fe3dc798b7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1962ac45883) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1736df2a0)) (leaf 0x1c631c61883)) (.fork (leaf 0xe21b43284d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1d239c718a7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1576a7290)) (leaf 0x1722dc5a839)) (.fork (leaf 0xea1a432863) (leaf 0x19222424809))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13e2644b893) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf21dc39837) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3483905a0ac15029442024) (leaf 0x126645274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x149e8c288)) (leaf 0x1762d459833)) (.fork (leaf 0xfe17c2d857) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1b235464859)) (.fork (leaf 0x14224447889) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x188f0a2ac)) (leaf 0x1b232463889)) (.fork (leaf 0xee1cc31833) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1de3b47586b)) (.fork (leaf 0x14227c4e899) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1646c1298)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe21a433865) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023846f8a1)) (.fork (leaf 0x13e2744d81b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1c2344668c9)) (.fork (leaf 0x1f61ec3583b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1d62b45588b) (leaf 0x1346614c0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 40 7 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 55 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 47 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 82 [84, 86, 90, 66, 114, 18] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 43 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(inc h 61 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 51 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x13be704de)) (leaf 0x17e2c45788f)) (.fork (leaf 0xf21642b849) (leaf 0x1ea3545a875))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1aa34c4a855)) (.fork (leaf 0x15226444809) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x16eed629e)) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d61ac3182b) (leaf 0x2023e440879))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1d239462865)) (.fork (leaf 0x1ba2844e895) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x15369f28e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xe619431823) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16a2744c895) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ea1d439865) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12363f272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1448d8)) (leaf 0x1622b448831)) (.fork (leaf 0xfa1742681d) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1b235c64859)) (.fork (leaf 0x15e27c4780f) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1558fa)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1616bb296)) (leaf 0x1822f45d89d)) (.fork (leaf 0xee1bc33863) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1722844c889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1ec3983b) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1762bc568ab) (leaf 0x13e84c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 39 7 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 54 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 46 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 50 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x141e7c4f6)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ee39c5b877))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee3646b857)) (.fork (leaf 0x15a2744888d) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x152874)) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ce38c53867)) (.fork (leaf 0x1be2844f897) (leaf 0x10fe18268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x15aeae292)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1ca1b432825) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1c23746a89d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be3446784f)) (.fork (leaf 0x1ee1dc39837) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16e2bc538a3) (leaf 0x129e4c276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x14ce9228a)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1be17c2b81f) (leaf 0x2023e460881))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1a22c448889) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2b7)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61cc31853) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1c22844e899) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x14d86a)) (leaf 0x1822fc5b89f)) (.fork (leaf 0xf21a432829) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1d6394718a3)) (.fork (leaf 0x1b627c4d893) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1b6354698c3)) (.fork (leaf 0x2022043f87d) (leaf 0x122814))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x1e634c59873)) (.fork (leaf 0x1d62ec5588b) (leaf 0x13766727e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 41 5 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 48 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 44 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(start h 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x13ae6e4da)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1b21642b855) (leaf 0x1fa3d4728d5))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e636c698c3)) (.fork (leaf 0x10ea1b) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x16c6d129c)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1da394718c5)) (.fork (leaf 0x1ba2744d895) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x14785e)) (leaf 0x16e29c4b837)) (.fork (leaf 0xe61ac32863) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f636c6585b)) (.fork (leaf 0x1aa2644a893) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d636c678cb)) (.fork (leaf 0xfa1d439865) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16629c51883) (leaf 0x12163b272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x145e84506)) (leaf 0x1e22c457891)) (.fork (leaf 0xfa1742a84d) (leaf 0x1fa3ec758bb))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1b235c6a899)) (.fork (leaf 0x15e27c4788b) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x180efa2a8)) (leaf 0x1ce35c648c7)) (.fork (leaf 0x10c16f) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1d239c728a9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x113e2043e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x14b866)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1422741081d))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b22644b889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1ec3585b) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x2023c4778b1)) (.fork (leaf 0x1d22c454889) (leaf 0x12fe5827a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 39 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 53 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 42 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 59 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x140e7a284)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1b616c2981b) (leaf 0x1fe3dc738d7))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2444688b) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x176ee62a2)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21bc3584f) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14227c4d897) (leaf 0x10e615266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1596ab292)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xca18c22825) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1dc39837) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13b8c6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14be9028a)) (leaf 0x1762dc59893)) (.fork (leaf 0xfe17c2b84f) (leaf 0x2023fc7b8df))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1be3746d8cb)) (.fork (leaf 0x16224446889) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x18c7112ae)) (leaf 0x1d232462889)) (.fork (leaf 0x1e61ec39863) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14227c4e821) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1656c3298)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d21a433865) (leaf 0x20230440841))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b62744d88b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021fc3d86f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1f63cc59873)) (.fork (leaf 0x1d62ec578ab) (leaf 0x13f8ce)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 41 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 56 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 48 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 44 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 62 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 51 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x13de74282)) (leaf 0x1622bc4782f)) (.fork (leaf 0x1b21642b819) (leaf 0x1f23dc798b7))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ba35462895)) (.fork (leaf 0x13623445883) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x150870)) (leaf 0x19631461883)) (.fork (leaf 0xe21b43584d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ea39452865)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1488e0)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xe619c31823) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1aa2744a815) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1d42a835) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x125643274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x148e8a288)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xc217c2d84f) (leaf 0x1f63cc7587b))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x11018f) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x185703604)) (leaf 0x1111c7)) (.fork (leaf 0xea1cc29833) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1626bd296)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ce1bc33827) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x13e2744d893) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1a233c66891)) (.fork (leaf 0xf61cc2d83b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1762b4558a3) (leaf 0x13365f4bc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 40 4 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(inc h 43 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 60 7 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 50 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x142e7e4fa)) (leaf 0x1622bc568a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x2023e47b8b9))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15a2744680d) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x17aeee2a4)) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14227c4781f) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x15d6b3294)) (leaf 0x1722d44c839)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ba3544e85d)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1de3ac678af)) (.fork (leaf 0x1ce2bc53827) (leaf 0x12be50278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x14685c)) (leaf 0x1ea2e45a835)) (.fork (leaf 0x1021842e851) (leaf 0x87))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a625449883) (leaf 0xe95cb252)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2bf)) (leaf 0x19e3346588b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14227448821) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x168eca29a)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d21e434829) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1d639c718c3)) (.fork (leaf 0x17627c4d81b) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e6354698c3)) (.fork (leaf 0x2022043c861) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1da2c45688d) (leaf 0x13866927e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(prev h 41 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 57 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 49 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(start h 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(inc h 52 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x13a66d4d8)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xf21642b855) (leaf 0x1ea3cc5a875))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1e635c698c3)) (.fork (leaf 0x18624c41803) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x16b6cf29c)) (leaf 0x17e2dc5783f)) (.fork (leaf 0x1d61bc35863) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13a26c4a88d) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x15069928c)) (leaf 0x16e2cc53897)) (.fork (leaf 0xce19431843) (leaf 0x6a054))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f636c6989b)) (.fork (leaf 0x13a2644a893) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1b633c658c3)) (.fork (leaf 0xf21d439855) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16629451883) (leaf 0x139842)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x145683504)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xc21742a84d) (leaf 0x1fa3ec798db))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x154878)) (leaf 0x1ce324638c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1be27c4d897) (leaf 0x11361f26a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x15eeb6294)) (leaf 0x1762cc5583b)) (.fork (leaf 0xde1a433847) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1422644b889) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11f80e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1de39c5786f)) (.fork (leaf 0x1722a452889) (leaf 0x13d8ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 39 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(inc h 53 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 45 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(prev h 42 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 49 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x142854)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ee3cc738b7))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13a2444688b) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1518f2)) (leaf 0x1c632c61883)) (.fork (leaf 0x1da1b43284d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x149862)) (leaf 0x1822e45b899)) (.fork (leaf 0xd219431825) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ae2644b893) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1dc39867) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x126e4648a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x14585a)) (leaf 0x1e62d459893)) (.fork (leaf 0xfe17c2d84f) (leaf 0x110a1f))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1f23646a859)) (.fork (leaf 0x1a224447889) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1578fe)) (leaf 0x1a232462889)) (.fork (leaf 0x1e61dc39853) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1822844f89d) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x164ec2298)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd219c32849) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1d639c728e3)) (.fork (leaf 0x1b62744d893) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1a233464851)) (.fork (leaf 0x1021f43d83d) (leaf 0x121892))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d62bc558a3) (leaf 0x134e624c2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(conC h 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 5 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 51 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1418d2)) (leaf 0x17e2c45782f)) (.fork (leaf 0xf21642b819) (leaf 0x10e1f5))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1922a444809) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x16fed829e)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ba2f44e895) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1546a128e)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xd619c31843) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1aa2d44c895) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21d42a835) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13a8c4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x148689288)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x10315d) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23646b859)) (.fork (leaf 0x19e2bc4780f) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x184f02602)) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xf61d439853) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x161ebc296)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ce19c31827) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b22e44c889) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61cc3585b) (leaf 0x120810))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1f63d479873)) (.fork (leaf 0x1d62bc568ab) (leaf 0x132e5e27c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(bitC h 57 1 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 54 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 46 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 43 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(bitC h 45 0 1 (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 60 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 50 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x14267d4f8)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xc21742d84d) (leaf 0x112a23))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ae34c63857)) (.fork (leaf 0x19a2b44888d) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x179eec2a4)) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17e2844f88f) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x14a8e4)) (leaf 0x1822e45a839)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ba3546689d)) (.fork (leaf 0x16e27c4b817) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13c848)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x14d69328a)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x1be17c2781f) (leaf 0x85))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63746d85b)) (.fork (leaf 0x12e25449883) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2bb)) (leaf 0x1b633c668cb)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1822844e891) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1686c929a)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x1d21a432849) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b627c4d88b) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1b635469893)) (.fork (leaf 0x2022043f861) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1da2c4568a5) (leaf 0x137e6827e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(prev h 41 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(conC h 8 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 57 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 44 7 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(start h 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 52 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x13b66f4dc)) (leaf 0x17e2c4578a7)) (.fork (leaf 0xc21642b819) (leaf 0x1fa3d46a8b5))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b235469895)) (.fork (leaf 0x15224444809) (leaf 0xd5da4346)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x14f86e)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d61ec35863) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3a472865)) (.fork (leaf 0x1422744a88d) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x15269d28e)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xd619431823) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1aa2744a893) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1d633c6588b)) (.fork (leaf 0xea1cc32855) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12263d272)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x146685508)) (leaf 0x1622b454831)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x181efc2a8)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1021c437851) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x160eba296)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ce1a433847) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be36c6789f)) (.fork (leaf 0x1722644a889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1ec3986b) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x2023c4748b1)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x130e5a27a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 39 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 46 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 42 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 59 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 50 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14167b4f4)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x1b616c2581b) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be3646b857)) (.fork (leaf 0x19a2744688b) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1776e72a2)) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21bc3384f) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ee39c71867)) (.fork (leaf 0x14227c4b88f) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x159eac556)) (leaf 0x1f22e45b899)) (.fork (leaf 0xd219422825) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16e27c4b893) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1de37c688cf)) (.fork (leaf 0xee1cc33837) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x128e4a276)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x14c69128a)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1be17c2b84f) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63746d8d3)) (.fork (leaf 0x16228448889) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2b3)) (leaf 0x1d234464889)) (.fork (leaf 0x1e61ec39853) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1c22844f899) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x165ec4298)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1d21c434865) (leaf 0xda19426845))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1b62744d81b) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021fc2f83f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1e638c69873)) (.fork (leaf 0x1d62bc5582b) (leaf 0x136e6627e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 41 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 56 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 48 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 44 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(start h 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(inc h 51 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x13e675282)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1f23dc738b7))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19623c45883) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1726dd2a0)) (leaf 0x1c631461883)) (.fork (leaf 0xda1ac3284d) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1566a5290)) (leaf 0x1722dc5a899)) (.fork (leaf 0xe61ac31823) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1c23746d8d5)) (.fork (leaf 0x10e195) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ea1d432835) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x125e44274)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x14968b288)) (leaf 0x1762d459893)) (.fork (leaf 0xc217c2b81f) (leaf 0x1f63cc6d87b))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1c23646a859)) (.fork (leaf 0x11718f) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1568fc)) (leaf 0x19231c62889)) (.fork (leaf 0xf61dc39853) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x14c868)) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce19c23827) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1181df)) (.fork (leaf 0x17627c4e89b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1a233c64851)) (.fork (leaf 0x1f61ec3983b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762b45588b) (leaf 0x133e604be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 40 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 55 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 47 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 43 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x144681286)) (leaf 0x1622bc56891)) (.fork (leaf 0xba16c2a81d) (leaf 0x2023e47a8b9))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x19a2b44680d) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1538f6)) (leaf 0x1aa33462845)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x17e2844f81f) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x15deb4294)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x10d197) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be33c6388f)) (.fork (leaf 0x1021e43a839) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1622a453889) (leaf 0x12ce52278)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x14ee9628c)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1021842c821) (leaf 0x5602c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1a625c49883) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1d6334658c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1c22844e821) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1696cb29a)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xda1ac3182b) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1d639c71863)) (.fork (leaf 0x1b62ec4d893) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1b635c698c3)) (.fork (leaf 0x12622c41803) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1da2b45288d) (leaf 0x140850)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 42 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 49 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 45 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 52 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x117e1a18f8e88b30d0c7c6443f86863e2a15ec2bd1d5910f615e8eaa886b0af4754442d857a3a9a214c2bd1d490bbe1778e9e884f0bbc74e442585de3a6a211c2ef1d31107e1778e9685e30bc4741441d85e23a02209c2f11cfd10361788e7c88030bc473d43eb801639ca1eec2fb1c390f3e17d8e1a879b0bec70c43cb85f6385a1e2c2cd1bf50bce1798dea876b0bcc6f442f585ea377217fc2f51bb50b066e682ff058236fa1d7c2ff1b750eb663d8956874331dc4a0439f98ee1a721cccc7b0cb10e4e236810886f31be462e88cc86ef0e4c14743758f5e20d21b9cc850a6a0dbe1758346812b0254147436d85421a444fb868486d7043463e43459f523eac176c2ed19090d0e7c380011f110d0663e8c8500960d3c02e810c867b320414f87b9111d0cee5828b0705210cb662b8b78864718ec405432199060cc402d8338862b31fc4048d19100d0bf66f98df5011f1a6c0478c8685ef1adc64042f19cee0a8c73c42ef9d261eec74a42c59d5e3ac415fc7d918fd0af675082ab1d450ade7318e61199638da080ce4b02023932005c00b1cba392c72682b900160be417d8e5d056e383470e8e2f00160bec1668e5d056e397c7218e451c6e38ac70d83151c150ae67108cc71c450ade7268e4b1c0632ec702400b86420af417d8e1f05f2384417b8e0105e637c417882b9057e0b1417782b7001645ec8bc8d808017002c6c742b7856e3672177c2ef1b4d0b161628db4857f0afc6e242b985723752178c2f11bc50af617d82f9059a0bcc17a8e331c6a38847118e1d1c1a383c7018e051bfa37ac6ee82fd05820af46de8dbf1b7236b40b88daa85fb37346e38dc902060bf2190c2fb05f20b347238e491c6e0c447178e1d1c1e0c566fd8df3196637d2188ce371c42330c71142ff85fe36a414b8daa85ff0af46d642fd8e8631f217dce13054a385217cc2cd05ee37fa166c2f905f60b3416082bd1b9e37446e48dbd1b7e36e46d6816f1b550bee17a8dde85f30bcc6f642f785ee0bd41788de085ef0bcc6f742f59bae000c6ec42f39bca0a846f342f185720b346e942b9857e0ae46e142bf858a0afc6d942c585de0b146d242ef85de0bc48bc91771afd0bc60058d8c85df0adc6cd42cd85720b046e042b9857e0ae46d842bf858a0afc6d142c5858a0b348bb91751af90b360058d8a858b0adc6cc42c185720af46d742b9857e0ae46d042bf857e0b048ba91731af50b060058d88857f0adc6cb42bd8572367c15e82bf22e245bc6bb42bf8016361215ec2b71b250ae615c82bd22e645c46bc42bd8016361a15ccd95056f31e46c8400b98ea360a004c0091a2e002a15ac0091a2a002a159c0091a26002a158c0091a22002a157c0091a12002a003c00919d6002a002c0051946001a155c0051942001a152c005193e001a001c005193a001a000c0011936000a151c0011932000a150c001192e000a14bc001192a000a14acc7b18ee323a149cc7918ea3232148cc7718f6322a147cc7518f23222144cc6d001509ee61f800a84c730f400542619876002a129cbcf0015091e5e6800a848b2f2c005424395c6002a11fc971000d08b64b78006845725ac003422992d2001a113c967000d08964b280068447258c003422192c2001a10fc95f000d087649480028437249c0014219924a000a10bc9210005085648e8002842724640014211922a002a107c7cd000d08363e5800684171f2400342098f8e001a103c7c5000d08163e1800684071efc00342018f7a001a0ffc789000507ce3c3800283d71e1400141e98dae001a0f2c6d5000d078e369800683bb1b4400341db8d9e001a0eac6cd000d074e365800683a31b2400341cf8d8e001a0e6c6c5000d06fe33d8002837b19e400141bb8cee000a0dcc673000d06de3378006834719b400341998cd6001a0cbc669000d065633380068327199400341918cc6001a0c6c661000d062e31180028303187c00141738c3a000a0b8c61b000505be30c800282db001c30b800482d7001c30a800482d3001c309800482cb001c308800482c3001c307800482bf001c306800482b7000c304800082b3000c303800082ab000c302800082a7000c30180008287000c30080008283000c2ff8000827f00242fe800a827b00242fd800a827700242fc800a827300242fb800a826f00242fa800a824700242f9800a823f17b400441078bce002207ac54f001103c62a6800881df11f400440eb88f60022074c2ff000902e617e8004816f0bec00240b585ea0012059c2c1000102c615f8000815f0ad400440ad85660022055c2b1001102a61578008814f05cc00240a582e20012050c16f0009027e0b68004813705ac002409982d2001204ac141000101fe09f800080ef02e40024075816e0012039c0b5000901c6059800480db02c4002406b815e0012034c0ad0009019e055800480cb02a40024063814e0012030c0730001017e038800080bb01b4002405b80d20012027c067000900ce03280048063017c002402f80660002016c031000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xd2c5de853a8bab00dc01c805b0056009463e8c7f0bb21f5c6418b93190a14ec5de846d069516c64be82908aab320431e87b9184e134c59b4537941625f4549420b8dce283454942019156229464941f3906a347c41941bd94b2294c14a41058b3a0ee201dc6230b4a07340e7871c806f31fc01c8c83006e013c02d803b000600a40158025004e0a5c08281bd022214dc5c985a3190a0d3c2a6834b178e0bb40f98201041617e459c8aff0b22071430e41f399062ab463f85a30b6217545c98555052a07cc2f587b9190117ae30885eb0c3e320c2f5892d0436268230fcb3905221a3c64381c50b2a2bfc30ec57f186632022eac7630dc21c822dacafd15f60a4229bc025037a00ac02d854d037a016c01580250a6e0a5c0138025009e04140de81110c7a134c64087b9184e016c0158b3705da0d3a2a2c34b19090826568820884c33b9477c42158ece1da40df4111822231f20decc7f0072320c01b805b0076000c014802b004a009c14b8b930b4606f43eb8206837b320c63f8b930b4615545568c810c860f942d8860d190a11b42308cf3069a1b84390861d042a1d9c3b48295037a1abc30f82910fa207ac0f985430a8a20b20decc8318fe2e4c2aa83e508c21b8410a81bd08da32042da8897111a09843eb85b7100a312462985d48c8731f42368c84842b085464141ff9452321a0f9c7b503fe2ed42f541bd837a07cc1484215842a25f454c4219890a180210acc83042a08644d0463d9902240c35788710b7518a634385508c47078c0ed871c8c4313d46484209921a082230fc72f0e861c8230ec1cd03aa1d6a30dd11b0562447230cd0510816414a30bd0df21c22d6c5ae829485ef044c63e41058056041402d8025069e15341768c850696028c0278027052e0f7c1f68bc71902185417b81c50b2215f22d1c8d90b451856481890706d5184e1bf857a8aeb1f5c5bf42f799021ee461385bb0aea2cda051c0a305ee31f2307d0232071181e84c82af213514068a185008c0716442bd410d98fa0a6408645fd9a0215fa2fdc48b0af117e61058201167917be642853d0695041601c8c830bde0f942f981048bd7181c3088b3c8b7f17148a745018b8a4532250c5eb190d11be5a38b4519250f962378c84820b31fc01c8c83172604121edc6e10e4108763e887b50a0108266278c6e837f308460c8c92820b17bc0148027020a23f4487860a820b31fc10487d70bde0bdc08285fb0bfa00e4641803b052e180c6428555100a16fc23086e113022a645bf81bf043908262fd85ef020a0bdc63f803b0c1a180c10487d7040d0826001803b007200dc2f782f7020a17ec2fe86030412181c14a81d50dc21c82104c0250056016c10483e50bf1082601d80370bde0bdc08285fb0c0616d414b8003004e00a401c8c850bfa0094015805b04120f6c0ea86e10e410f6e14a861107ce0f941ed834d0a7e2cf425081c50aed18364818c808c03163c2c045538b0233742bb421d843a154a104c601041223f4309420985ee041430185b50aaa08242d2460185ee04142fe8c850c1a0f941a685f90a7e1b8430786010c220a540ea86048c27243c30546058c0a1d6a307c7b9190116d62da86030c1d1846641822b045a267a307cc7f1022207c402460d85ee17f463f8c830c0e0a540ea81db0d0e1824305890f0c06155430682910426085c4d0460d83d61692305c26f19b609aa304c8d90dbe1c82303cc83043e08844cf45fd8e161c4c2fe86059a3e1d72301c7090e221d6a103cc7f100a081c401420b841631fa300cb391ae62cf22ffc7b1113a223a2fec70b0e261d6a100c20118fd17ee2f78039190617cc2f78c7f0072320c01b803b0052009c2d845f9990a14d41a645bb8b7632022fbc6db0d0917d62c7857a8be7176c2ef85b68417083410588008b632ab42d885a30ac917be65c8c7c8bdb16542be45b9986216e22f5c3bd19e20efa2f3c83d1069177641e85d59082324a2e7d0df09d643822e5ca55192517168a382b32291170e3dc8b368b83240c2dd45b58b6a31f2100c201040620022dbcaad0dc22b4c2db45bf98fa206440a85b48b7b21d443982908b77309c2dcc7b9111916de4c08a948b6b1d5469787568b6721c443782908b63236436f871e8b5f1b9c38f45ab8fae2e122d2cc81112e353c44745a391d20714136459b83c6082414a4597905a350c417457590e2134a2b2c71f1a5e1c722adc1e50529155663f88031a8620022a9c1ff052113162628c868aa3283443886e70d09153e50582908a9b32141a78cf5069514ee631898116f914de6428bc706950d3e1a78c848a670acc2e2452d853209d2294cc7f11b21f84288451392622682288cc7f0c722e4c401450f86120c0c14744a38972130405284e705250c4e18984a28a0b3204614888c8a030a8c43287930f1d13fe13e81c504e1137e3da882c89b70a8c3c987dd0f1d135e13a8ce304dd13562048405052511fe3e8847e89a72c04581829089a317640eb818304d513262428582898f2afc5648c92894b30d4640439d948e12921cdc39b073a0a3a262c229144a1296525829489470c34147447f8f6a2c0c3c7447d906e34fc418447b822e04641494479872e0e541474229990e28841148a2488ef0e241c2828e88eb0e341c5828e88e70d541ad829288e345b48be434386863e4a231c3431f21) (ReplayFast.packedGroup 6 0xb1475a42fd87961ac417e83b505fe0ebc3674683a0a2414c1c7870e8d030a8434586848cff20ec33f40798542020403c467b80021a0a33ccc7f107e1a022facc7f171e1e844044581854219e202dc37f0b1e016c67185808be70a5c33d42c3968a2d1c2fa85f284130004164848705850516151817702ba0512004c009041117de15085f68aa30a842a847cf97122e9c5bf42a7853e0a9a23fc2a308fd1a7e06782a1013a0e040e1869e8dff1bfc42f836c87f30ffc65c83f88f9b1c8469387268f972a4c69a8a9a8f9309b466a82708f8f15fc683857a8f8b1604671857a843b2c0c10e40bb854a02ea3e1c89519011f064488c808f7f224c64047bd911e32023d3c80b18fd0ee61dc8c868f4b000449547a38566310a2f4c00512e50ad615a85e88db30a9436c479d944e321a3c7ca23190d058e3dd8c7902c51e3600082c28d73028c63d86b88d7b028c63d86bc8f1728946434675800619d23c4c2af15c91e1e4d48c828f0b0a8c0a243b7876e321a1ddc3bb190d0ef61de8c8687830f046434481855e12021dfc3bf190d1e0e15587ce8f030a8403c43318662320a3bfc29700690cbe1978c82860300141804175855605d2037c00300dd0aee151878e800f001c15d43498692321219cc33919050cde19b8c8286670ccc641477d900e31fa3bac80918fd1d864018c7e8ebf2684641475d856a31a23adc9a519050d461a88c848eb30d1c6424757801231ba085c10b18f904260848c7c8eab1d6c63e473185421a1231fc75f18f917c63aa8c7c88271d7463e43cd8eb231f217ac0090be101060208c830c7e31fa062c413018a39ac15b8e611cc639b43b58c7d1c9a394471d82f51c42036471142b99c421bf471140c58e620f347268e4b05720f347258731018a0bd471e8e2507961ac417e83b505fe1b3c1d78db7194e36e215cce371c760ae417a40c59c42031471141bda0a206f4829474b86320c7c14740d581aa034414747479dbe210c7704745891e0a3a087c10f18f90dd641d83748cdf11f4337883f05291d0e52e8a6519251cfe5da8b811aba2de2367c6cf1b950f361e68e548e6f164c89d47358b2644e2398c3cd1cad0bf617e8df68d631ac4703472f974e2e022a0c9a3190507f60fc8ccf03f914be2a0852f19211cb68878bb722211c6e0a6871a8e570ca42398325029a12dc38dc0a703f50d767ff835d20011c6679788a31e611c568288a4d20a51c4e4ca831b15251c467b6829f1ed51c3e52f8c928e1b22346404335866a320a385c00106fa1a0a29fc53f19091c2664183390e0f329419a470585aa0ee2380cc8706f610ec1e046f581ae176c13b46f197fe2fe464946db85aa167425c46d79492291464946d585aa163c25c46d399021ad428246d18c622682312c7dd0fc60a4214fc29f1902242c63e45c183b2075c14744078d6a1d521f5c7b91059015602a8c84879f053c29343c58ca60d361a68c8486231fc43f9829085f7122c28f84b885f30a5c31242f18fda1f9c14842ef8b823202166c9f713e60a42089cc7d06d632e408942bd880e100c64841019ffe0da480040ff952a3594548400b8da21b4c15e82ef05e63a4417883cf078a002c16682f905f639cc7308e751c420c4407f8e231cc61c0c6fa40ff9bf6383c0808e231c42398c7308e031c0a03fc3958c7c820338747058e1b1c62390c0808e58878b0f1471583eb056e38fa1e7c3eb056e0f3c7218e5b001639d2369c2c51d751b4675e8ecc883b0b1475c42f3883a1b441e68e5b05e60f3c72246d19ce20f3472a8e4b1c9a39bc7318ccd1cc10f361798e411c7e0c4417ac2c11c4d0bce16083c51c590b061e686d10da60bcc17a86cf05811b4e17e8df88da31ac470446cf8d9e31f46e486531b8d1b3e6e380591b911b367bc80071ef51b2e7db80051f711b267e289951f8d1b1e84583e521191b16881834b2209164e89a859322651b0e8ae82b522bd0f768b2800922cd0f3e1e28e3107ba1ac417c8e0c878b0f3c36182fd07891b0e3588e0a8d7f022c5538c868d77120c25146b79e5e08f479846b19c06028c70246a39cc2398c3bd877505291a7e04280788d3b3d641408f5a8d3718b438f4689854a0a4a341c2e306320b0a340c633101519fe3d788328617000418582c9058519f686f84ef21c119ee36e862d0c4919e64fe868f0d0919de36d86dd052119ce64386711ace289a338ca1f190d19be4168203106119b648187b310590e3e82890530c32299c6434377871e0dda335c06300ce07da334c07700e207da333cb7b1a8e2e0a332cc8508e60a4c025854c8cc72bc457982908cc3201463f465b990a11b432cc051068d190e63e87590c860c863b282948173320c19c8321098212e405c80a50525195e28d85211921195623d8293007e03f2273c4e709d20a4a328c0c701920a3a327c49f093a0a3a326c9e713d20a52324cc87127a2a8c4fa8c010c21191e6438a251aa6289a321cc7d0eb2073c3aa461f88e60cca30ec26d04ee33a446646119442321a2fcc58f0916160a2fac7770ef2324a2f9cb4b168e2d145a482950ee21dcc64945eba1be2d3487045d594c629a414a454f88e60d3a293c1f7195e07ea1a5c527172a320a02dc37f0be9016602c8c8480731df43bf8c92806f28342a7402b8056009402d8039190631fc01b85d50bb22e4c3eb85f3190a))) (q (q (ReplayFast.packedGroup 6 0x7760ff81dd0c2125a618e8317051d259e0e081c3051d25967ca82d91f2d258e7ca82d71f2d24ae272892a8f231e4415d49618f722ed41f5895f832620d23d8cc81113a1ec24adc2bb0521255e63e82990211255681a8953a092417a03dc07b0f01253e14c817d04d50b9e173878c929b1d840cc877492932e245c88c92928718945bd4941976a0faa49fd0c31273435c8754935902e20542df8819075e1404213492d97721d5a495c4e3192124a644f8294924f227c36c492585363242491cb930fae2ed45be49218fa21f54148491f9e1a3c8a31bc68d0e6106e631b854103721982315c62b05f1081610782050f85068e3af81a30f0d247631a87650e49246e63e87630d561d5248cc1c5122f16542bc49158a56145a489c69911c21c7a488cc810f721ad4618870c921f236447d490b8ec61a4c391446f95422ac423747b18f621f0a483c8d511f71f4c46648ef990e0b4c20283c091d7060c0c283768fd318bc17c47e58fd21f9414848dd8c661f32318c63105f123462448487051d233e1998cef066d232e34a87630e45230e5758aed052122fe46a81b18fc223320d6c1ad0362135245ecb4916960a523a2c48d0e8922ee6138c8091730b1c3c648b7990e165404283b8916b233447c8c80916716440e4857891570b2c3c648a5811a0ee2232c0d708ca10ca451c58f0b05228657a8af70521226e44d8aa9089e321a44dcaaf1905086e10b821b166d0b5e16b893f1905225e82f90610c3241148139030884b321c5518610879720044158f3b100e0d0c7a683cb0d92213c79384251fbe20244298f3d0d9a402c405860f1ea2407c819840d085a3f847fb900d204240d4439904b1102417c4419073110e117c40b90b30b7e430c20e90d7087a43ac2808815103122568718684912742ec86a4891a176433a22cd0ad21021162447d05720d5108e2119046901f40b4823480da05a4102405d00520350d161a28fee90133f647f746cd9fb23fd2212c6cd08491b2636686c8900f3cd47a448059e6a3d3a401c4291e3d20067848f1e8feb3c24792441f883e3be23f9cec31db11fbe7618ed28d8f1b1c872880f21991b1e363880f21a11b1e36387ef101a42ba363c6c721791fbe3ef84591016420a3efc7db101241b23edc43f100e416221fc423100a410a211c423100640ba211c3b5100240721dac3b50fea401a1dac3450fe63fc21a2c345076a108c21f8f9c868b0d147ed43b58fb20ed43f78f608fb31e843ef8f4a8f431c3c3ed8f368e1f10a43ec8f20885310a43d08f0a8853107c3878efa883f0b142148ee6858b0b1420f8ed4858b10041628ec4806b003c006829700a2143c01a481f87ca2b6a314c2a10d4a18a232fc9110cbd1cde61b895a8d9f319c56e46c198ce1b02361cc65182d17966328b60855b31944a14167855a059a154c5e5055104d62f2813485830b0440f42ff8582394417f86cf1cd1100616084010d86394a358c6b10e6d2076358881c902f205c40e488da1ba43c2445d0db21e1222686e90ee910f436c8774885a16a4322441d0b5218d220683b846290ef413c8324875a09a4192439d04f20c5218e826906290bf408c81d485da04a40ea429cffb202121467fe9012909f10d47f247f18fe23f9a1a1cf55068521367ab8342905f3cb47a0482b9e563d02414cf2d1e85209e7808f148017002c778481f9ca21002160c81f058238a240fce251c7910f68a9881e884f454440f441da2a645621d7d15122b103160628eda801703140058edc85e70ebc76340c5904e107421e8427018a0bcc7474827875e3b2a411c3af1d91207e8aa83dc8b7f45142df4737a2621cda40ed12f0e6d1cd68968734903344ac39a46b1a2021ac240bd0ff0d611a2e87e868a902b43ec3454685a1f21a12408d0f70d09203e85c86c7901a42aa231d08908c5117e843845e8c0f421430386c72125181e30390a0901b202c406907f0d8e423a406c6072139202e8348809a0aa201e81f8805a056200e80c8801a0061fd67f687f3868a3f5a21acfa508691fc67d38434885b3e8c21644259f421092365cf9f08491b267cd8422868b10fc36486cb1f320d147d646cb8d963eea364c6c91f910d0e7b48342881b3d9c20643cb9eca0f2a388cf6307951b367af83b4887f1fbc21f86cd1eba1c447b746cd8d9a3df23f7cf470fbf3ccc3edcf1d0fb33c1c3d0cef70e1f3b8c214ced1083f0b1476044019cce0bfa162c6cf058a10a420f8e891cca1002162c2c51d651b3e72786c39c4a38e217ecdb905f911c66db82fc87bb11c41ee86c322c50f761ee916a88e311c436786c322c11b3e1ee91688d631ac488c86c522191ac630d91248d171a2c88b86c522151a2e30d91228d0b1a1488a86c522111a1630d912088c7118c363909688c7181c852445f88be1b1c84a445f8c0e428a22cc4590d8e424222cc607213d10d621a8459068a3ed222cc6cb1f8510d63648fd0885b10b421a83451f6510d63658fc0885b1b247e74425884a10b41a28fb0885b1b2c7df44258d923f32211c423084a0d147d744258d963ef2211c6c91f950d0e1a184230e223dda211c6cd1f091036231840d0e223dd2206c6cd1f050f2e22f83cb0e223dca1e5c6cd1f010ed622c83b50e223dc21dac6cd1efd0ebe1d78435018a3a3421243af858a3ada17fc2ff085a108c2068e8a85ff) (ReplayFast.packedGroup 6 0x3c8c79c4a0f98fe18e4507493f902a1ba449f4b29a1d62052538c6ef14e12c9e5518c82964b2a6c6998a90936730144d94b239366321a590c387163f16542c14b1d90761eb441a45b98b723202282cc810d6621c42824b1b93fe280c1484b19932227fc5494b1794061acc398444f87160b1c181844e962b00f419846bb8b3a0b4c35d4b139e7e3c647914b11990a0c1c1b94b0f84e633041354b0395d22c0645e8b3e95ef32141a68cf30a8918163028c7c95eb0b8c1be88aa93cb27d44f24af18faa18b417c4aed934225bc14a4ae5955a18e43904ae393ea2b865538a9295bf1f542f94ad9819e2b6256ec2691e89188686f90e10cfa1882199cc83066a33b4199461f9906147c30f4adb8a3e320a382c89b155a2a9c6418705190d2b6604e878094fb13dc1498b5b14f92b5644d8a9695a741cc86b845f159f1ba48614649811a192207dc0fb01f207d2566c08f03ed0ef667683bc958f1a5414a4ac198522fd2383cc830a3e0c1c239870701712af6347893705212aee64383c119620eea55acb411a7e2cea0e6cc87039a1a02557c545069e14fc1768b36955721846028bf4951321b46138bf49503000c20a82928c3f320c183861e94ff052c0fa4a7d80060a5253ccc87126e30040ff4a7799060b5405c4a7592a21e920a3c1470f0a026c0fb4a738dda29c65568a9294df052c25c436586ca3242535cbb5135b26044d64287850e07d2533cae9184a2fd2532cc870cd2022c1de4a5d86d601940844a5998fa045c04b810e906323d441845198a3224524e2c823018a3bbc77689c50fe50c863b183208827320c16a851f06610f3663e83cd1a56104a52acaad152902860fa80a103f1047608d811d1921294e1be82e91171293663f879f171e1d82483c8fd120d17ee2c785fa9493147c36d4a41990e023450c859d19fe0ee24e7d073110e117c40b86e90b7e430c4e790d70a0243ac40a8818947b0aac14a49b1990e26c43c749cd88e2273249ac72d126922064e8888088b325944e88458912b1cb444a48118e5a2042303c9d10c0d208e23888228d93258c36446cb92c61b2a3d0c47105fa1e847a7442d92c610b2427c963109d0bce23882f2818b11c4062434585fa11c44b18344900711c417e88028e1f11c417e870e887f0bf44b18471087d0ed617e847112c60ed480d47d988e20bf43ec4a3b85fa11c43d08f48883f11c417e841e858b11c417e82c4880311c417e8400856f11c417e82b6879725944b1872d13a20f2a214c47105fa10a479248278016209a211c47112c60bf421148178e5a205a358c72d0d612076396881c8d171cb434548158e5a2052442c9651109220e4b2888288bf274422f446393a241e42314a3592ca42c2374c96521650b6637286e905210b5e16b82d9190d28ce14984e705a612ea518c17702f60a3a517c29309ce0b4425d47ed84e6332413a46dd8dba1fb43f44a2983060614147464398fa05943228642944331fc33c8633107e288210dc86910d623dc3dc821b05221f940c083ea944f27a42408c90944b23f43f588cc93f727ec4fe8290944731fc3d38a219a7619824d9caa71365287e641803d119d286e4818c80882f3cbc11d8f30881f103c20b8c90866f320c1ad803f066d2866643808d0b3a0eda50bc27d0f9128566408c270f721f0a508ce630ed639824cbcc87205218644cb4a0f91c21d82504c2fd08e20b143a38260940f2a9c3758a92940b0ccc4f4c35706b232424f3c47305be0d424f2caa31525278e7f58c85201a403c4f0c35d1fe6277e7e98fdc93bb4024805835d1fa620224edc72d21b2268c446881d102a27662df89d7903214044e749d58b22071429349438f7a352c38642539726250a122c24504a62cfa4e9c3e50eb1002e2388ebd139a002a4b2d0a715fe42a2238ce85029e3a1a17ecc7f05fa18ec238496392c6259464349d1a0fa024c83d49cfa2b610f24e6c2f30189272e37986af0e61272629a8516938f1bdc3258630938b1d1c75f49c398ae1f2a4e0c04700561dfa10cc5ad043123be0be817f16f5022604488ef052526fe6138af917e926f614882f1080b1bdc32582f885c30b8420283f8844b089459f49bb80a63212066c0cd01962a4a4dcc6f30dee0a42496cc531259136e14885b50f6e136a2f8cc5715de2fd20b8cc7f052218943c9894c82df05c40b785f0923b1d540c885f08c6b1d9431a891d136f349439049b58ece1da464949b38d3218424d8cd2703fd26be63e87630d521d52022c02b008a1dfa2fbc6af0bed26b65c985aa935705f414c860a8edf0b2c22742278a82089c3af444f85ca1e32049c093157a113c64140939576321a03dc09300f508961128b368b0b16842c285828edb1dbc3b68c9293530a6463e49a786be0a4a4d2c83b052920c641e8830934743ac87685cf2196434a497c92f0f49268679788ad1e61267e3a38ee8933714942cc82b4932f40c417fd04520b50b06357870c856f0b0415b82fe931f4024250cfdd1fe5022664380890812128220dd0510836414a4c6c9490cc1262e3d78b3f041a20d24c4d0bf21a5261e458829492fb252c14a497b810e08c40fe495f87d61ee44af49799e0a3c324bbc1d1052925d62c8858292e7046463e49718c4a1e424b7cf2f11623cc22ead0510baa414a0e6c1d3039a1e2a4b6c1e903b61e2a4b5cb9316f5)) (q (ReplayFast.packedGroup 6 0x2364334425d9e8a2b743f0825d11b2043c64088f90cd315a446640b19a0e177c5b483b7152626444c98a9707ca32142ab856d03f2019c11c8231190217242e9899d01623d1456e87e10ad2097408788d9139d02c62ef8d0716d20edc6428a97152615b42ab81f900ce32042e48f19046208e44c08c831fd6265433486ef08923294683906720a2320c1ae8fd50ada3bcc7828827082e3c64415869d0686213c4298b69202e183c08a8ebd139a1fc477f8f111e4e3cf47a8840d085a3f847fb900d204240d4439888107ca052c2af856f224e177c2ec85d321e627a464886210a460cd405884b50ca242dc441888f159631f4088805108f119a668385df16d20edc7f58c8515262604641835d1faa15b47798f05104e105c54b8f1910561a741a1884f10a6405c307855703f208c411c905107ca265408a8ebd05e6052c71182f70abe44f4833856f224e19a44c08c83132a17242e989e9143e11e2334ce37080217642e485d3138a1fcc4cf90f313d2289c77f8efd119e148c7888f0d0cd23c9c5898f23096a3d4479c90b7081a3d3421687111fc21b2c7fb8fdd13c63fcc8109009206a407c43990311102412c441905f20e6117c37490c313b642fc51a860720de416c822903d08f20f84012834e939f23e4466499d9302320c813902905aa0e8c3348523144d223e828913d207a0fdc82482eb20be432c4e747f18e8e3bb2377cd070bbe2da41db8feb190a2a4c4c08c8306ba3f542b68ef31e0a209c20b882b0d3a0d0c4278853202e183c8288a97132a045475e82f30296388c17b855f227a419c2b791271c6e10042ec85d3138a1fcc4cf90f313d23bfc77e8f111e1a3c9c5898f231ea23ce42068f4d085a1c447f086cb1fee3f744f18ff32042402481a901f10e640c4440904b20be41cc22f86e9110a1afc81e847906ce1b2440388011412393472587530ea201440698b6705321f5c4a046bf87ca32145658c7d08f20f84028834e876f155c35f8aa7076e102464346699906265419c89e919090ede44d8aa7155a321c1db82d5190515a6435886905210836106829485ef398c7308125142231f208ac4170ada3bcc78288271a0e2da480b855f227a419c2b791270aae177c334866b20a231fc75e82f30dde388c2b48f1910562cb44cc8e61133a3d142ec869d04fa092c120834321e638dc20089c50fe6267c77f8efd1e223c347938b131e463d4479c840d1e9a10b438887f10d963f8c6428feb16aa3fdc4c0885113c6320c7ea902106ba3f7442e8ff32012407c81b887311022e5c5b4901705e6398420087f3133e3bf47868f231e723d3438886cb1fba3fcc804901f05ee0f945658115207a392c1bf90491412409c82f8801206241cc403904508be1b2482d86e9101241bc442880b0c0e203451a888f218a11645b64b97952e1afc683899d0bbe1bbc2b68557165a19ac4cc856916aa26047a28f191d7a31fc334841703ee08e4711827d1c6e177c6838b690bb2092c120869d1e0a15b477990f304f2174c08390510abe44f4833856f224e2d9c54b8aa706fe321a5b3ce610802271477f8f111e4e0bcc3f9899f1dfa3c345898f51081a10b47918f391e9a1c443658fe31faa3f747fc89e3104e20ac1a187f110a22da480b902110ba320c642835d1fd63fcc804901f206e21cc44082f707ca2b2c08a903d1c960dfc8248a09204e417c4009073100e117c36486e9110a0d9a5aacb6915262a9c5b3499d8ada155c1278b2c933301ac5aa456998fe1f5c78c8c81172e0f943778e231d7a0bcc63f856d0aae19a4828866b082e0a947798f05104e341c5b490170abe44f4833856f224e15a42ef8ba3011e022c04386bf00d601b464390271c6e2a4c73081fb11d210046428feb1eb61c8c38f89c50fe6267c2ec824f0492092c1208243032e26744cc8eff1dfa43cc7a2810f1e223c345688acb0e7a1d9c39c87411e460fdc72582eb05da2824865861712820f2c4dd90b708f22e3c57388bd0f0a1cbc3dd8b3b183e2e825d1c56d1de63c1441384171e3220ac6408b9707ca1bbc7118ebd05e631fc2ab866920a219ac6838b69202e157c89e90670ade449c2ef81f503ee02bc0838073047239842ec85d3049e1a7413e824b048243cc7a283431c6e043c2008acb138a1fcc4cf8c851fd640f41fb8eff1dfa0dfc19f8f111e1a321c8138fff1e4e2c4c7918aa71ea23ce4549840d1e9a260421687111faa1fc47f086cb10a63fdc7ee89e30c1e3fcc8108863206a2204824905f20e6117c374888506ce1b2440388011412392c3a9875100ae25025d0cc931737302c3ae4b978dde341c5b485df152e2a9c1bf8c868ddf155c2b6866b0dde155c2b6866b00e601b40fa824b04821b845cb8c7c8ddf07ec0fb806b0dde1b8463e8241172f0bdc0878cab19091e9633189370f490d9e6428feb1012402c80f9031208a416c8378607146a43145b68459111e20344058fff20020d8e1b1836719212e56447845896db43044ed4b6993f20dfc6434999a0020d744cc8c82933b3f544ce8fd293af43ac2df881513ad2d9e1bf8c868b63260c2d84b6180ae042a5aac07303ed2d3e2bc8d050afd2d1e5538a9c966b320435688b10f7f1efc69e87c096672c6c148899115212c5e373868d10b22c5a598cbb505e22de205bc0b705252cb60fa806d03f52cae6408f190e32) (ReplayFast.packedGroup 6 0x27362c88b4e905320a47938f18938f07b42c787c4938b29c413549bb93262dea0eac72103aa1c7a441c27d038a09da0a2c14b02891ba664186571409118e23186e88e23118c44146cb8e221b2a442c0c51ddd1ba637488848fbf1ba486244598c0e415c838443588b2258c17e84710fbd10b62168963086a3f9a4d2c42d1fc5212e2168fe08c0f181c51a445fa0ea117a256c0db0959212630c8c870baa212c42486828dc703643718c7c8dfb036437e8c7c91d323a463f46fb81b21bec63e499f8a9a2aba1a3cc85167e2cec5e382ed068d12ce33184b28f4b05643d2499d82a605044c98b3093371d2c147874515e9261623083e508da217463e4385862e0e143b743b782b20eda452cc870b3a22924a1c7d5138d190e0b086428c032be457f86008933167c60a43df930a0f7a0f0c15b03c1113e24c844e892f0c3424b8a529257192c56f48cf89f229f2246c48d06fa0b2c33d444b8896266a447c8cf19050e7e047839e87430b5c1d047f390461fca440c68f0d66154242ecaa70dc22a5a00fc01f00321352258c34b096120be14f87f1928632023cbc99313220a423b5cc7d02223314085471398fa0a645b046ef9726089a36ec0f519211afe2ec85788d3b193c3c645f58dda15b647b886d121d157e839845e8aaf2bfc57c857889b7014c3bf44b584fe09e464844b385220bc43d9885707ed12c627184c0895f320c5c986390ebd12b606e828e88af18e431d833088ab089c14a440f98fe18b452643f78f2e0aea1efc64b0db90f2e5a4894b16750f1e1128294876f054c4f689510f490d9e2ed857c867f2acc3c44333981e1d72191c1b7032220da159c94b12c20a52140c4bb0982053c1a5876084bb071412cc27d03f109062ef85db164908460f0829083db1244249828e83cf11a421941e182aa050c42b84da826b033c069828e822b22044414007800e34d463e83e5022a155c2b6814b190a04d40288478800f001c63f413d9302320a09ac1350496090452e413580e6019c0858259022104ce5538a9680cf018c03381f8820f416c077ca3520de181a02ac307164e1c4a003c5d91a0e177c1db8055000e041c08a81e103da15bc893855f0aae15b42e9824f050209f413c824b048209247a287d716d22a4c4c08a9707ca32144ca814b1de6419c09e806519020494390863b0c6603bc29984f5095a1394257833502662b2c1fb8479067e1dfa099c2a518fa297402b833f00b22ed41fb867f0f7230c40f3829481df04946428c83003227a446780ef1922148c199845508ae04d4099803508f104f671b898119060f9464289950296388c0a780bb1e3204f40588ad1158611e41ef89bb069e1dfc4f4863b06460acc39087610422252209ecf051d7a0bcc17b84010fe6267c77e8f0d1e4632144c08c8306ba3fac7ea869d139a1fc477f8f11082e209c5b4901721e641440a5814f054a44f476787470cf21fbc13086171002201c364825d027a14cc49584b1219642dc1e5837f204d09768288c851302320c1ae8feb1faa1a7478289cd0fe23bfc78882f305ee10043f9899f1dfa3c347948b131ea210342168fe11fee403420b8827105e0d0c427885316d2405c810885d1e463ce47a687110d963f747f99009203e40dc43988811012202c819904b20be41cc22f86e9110a43cc1f2899513d226741b386bf2079079e4a58b38824b04943b58c7c821f18ec19a40b198fa015c0864055800e041c08a8d0716d2177c1db8a9707ca32145498995029601d403489811906174c13c824b0482320408783c708f2103c1ac834f137601543eb8a1b1281001e2ab856d036615b42ab80731a0e02c45b485df076e045454b83e500c6052c0f383b70162023c04380610bbe341c5b48a970e7a001c64041e79902001c14f8c7d021e034c23c41b380e201dc0fc407380d601cc0fc40618e4634643924027907e2692003c5d921e6174c2e485df0ada157c6838b69076e2a5c1f28a93132626440588063010e097408a82f70116409c0f38061011e26044ca8417054a419c2b791270aae19a400387d70bb243cc683906720a22da480b85df076e3fac6428a931302320c1ae8fd50d3a105c2b68ef31e0a209c75e89cd0fe23bfc788882f05e6388c17b8e3708021fcc4cf8efd1e1a3ca4589884d109e214c307855f152e0f944c9899104ba3d44206842d1fc23fdc8069021206a21cc440913d0ade449c0138acb207a0fdc82482eb20be432c839845f0dd2221437781b2804f09642ef8d0716d20edc54b83e518fa044414c80591281001e7f58c851de60f940a589c520a22da480b8c8306ba3f5434e8f05104e3af44e687f11dfe3c4441782f31c4638dc20087f3133e3bf47868f291626213442788530c1e3d44206842d1fc23fdc8069021206a21cc44083e50296053c89e8acb207a0fdc1ca847920920bac82f90cb20e6117c3748885000e0afc26b80d30365001e1f28c830bea346439287390eca250430b8a31111e135c85b8027096a12c42598b8f0a660cd400383148beb0f9464187230e3e1ce43b2863b1282185c44790b7096a12c425985f50a66001c19a49c598fa043c06984788ddf1d4414c89408367392c50487f51e723d3438886cb1fba3fcc804901f2062411482d906f0c0e28d486289db21ae42fc44690b7102e17ac4eb400793d206cc00346698fc2)))) (q (q (ReplayFast.packedGroup 6 0x206428046dd994a358c65440eb86620cd407586dc99532a9c4f586e1194f2b2c54c4ca593d62b2c42e4ca38b3e300425c4607976e31dc06c8606886b2edc06c8c770869282663b80d9141124d658989348d0b2edc63b80d9110a1cb4238896513a2258c17e86c70d09202e5db880a8f43036463b87a090bf2edc42f460f976e183a1a2c0d918ee0d12401c0d918ee200a387c0d918ee1c3a21fcbb718ee0364442843e8fb3036463b87d89477036463b8a3a883f036463b841e858b036416242b781b20ada130cc7704c110a663b80d90851209e63b8826801731dc0058f011e2d108e5db8c7701b2221421145bf962616fa280cb130a0132865db901e993f31dc77f4c9d98ee3bf264dcbb7204132662da87b7166d010e021877e9693192c5a44929913a24a264bcaa718c21bb45494c9581260cc2647cc311565276663086ed11990ed663b8bb701b23fac1da481d962620744ec4c8d9e763c144004c8b8466324239fcaf90e7d201640286ca97c3052c5f048bf91f2215445f40b780ea017405b4c8988e6223a17ac46b05e9153e5c0832d1aba153c6414b13990244f4619913e835f3ca458941ad835a06bc15e47e58fca23f4466423b8e46346c3934237847608dc1494c7b8b5a30cc5594c79838a273263bcef3038e3bd263ac58f070e15e2639c5d7070e17ea61acc350aed31c62608ccf097931be095810a982f416c60b4c6d959e435a635cc5106612c562268b1498d32e4c2ba4c6789aa0eea632c7eb0e7d316e16a82fa900f201c364461f99060a4c01f861e989f0b546274c518c7631fa627c58f0981313618389e9192214ac1a84c45844208b455a423f89aa0dfc1e14223844608fc55a4a41889a2902621cad112593106642846d00ae321429e83070eb110063cb8b788573036463e8e4b14220b12115c40101b3388471182b901b231f210fc21f04562ad261fcaa3187b0b343e54c3b90963fda61cc08f03e930de24585d7072225d261acd0b0af9308e64087b9176a0892610c48b13993076239823113d119c664386711aca1e3a200c401056e284472646bf838e1afa4a1c98312852dfe256846118052cf65c08d6316fd2af664389b1157a191a460c29f1182182a532cc8706fe16540458a65081233b41dd4911967a355c59f448199021ab4525833d03b6191a1b8cc8112062442027c12906e21202019c04f00ba0cd2018c03300620cd2520cc8705aa290253ec43714f928f620a8a6314791fa637587e898371b2c79c8f4c98330df414742e186fe0b8260bc0ef217d2d0e4cb80ee85c3135417083fb012e0a4a4d9c7b916851f6e4d98c8680e30ee403883c08c0f2214303847112c60bf43ed90708d9722143654435910a10d2364c8850d911036442840c909b22144264343910a0d0a1a2c88506890ed644283b4982b163c24284c09827309c55943bf990e0a4c26a82cf077d28f651e8292981f1d1428f8516978b35d4556820b178a2a4a605c1c504fa273a603cc8112061ee435487f087070e0c4fc8c869583280456043ff87fe01a41fa4c0388760dec2194bff806e0a8c4cd4af3956e18e438f495798fa015c4ab43f795e60fda5fcc1cb072e027403c4bed829a13a425f49799e7a2c4c38c897897cf31f402b811297cb16442d68391038a160a5f0c59d03e92c361a58b0d15fe12e24a6c89b0886113454989f5190d08364a6820d0ee916362c682b497bf132c8654bdd92061ee444c4bdba1ce43a42f590b711212f6686f90e116ba2eca5eacfff200204044d348379802299a29fc837106a016429f875897a72fdc5fe84c6898b1314643490798ba21844834bd1818231f2563c0a50981131656384c4979f0a7c41a8225004d291e3258a529277321c523893a92b7050c0aa87d10f2a1ecc4ad4a8998ba2a2237bcc5713261bda5e6c9811546270a5e5c7d718fd2eae642835119560d325c3cb8717562e12432c86510ce0a42326cfff0c9a40025e4cc850a86015c3ac4bc7853e23dc27f4bc58dd60cea5e1c7b705752efe62b898113c92ef642d89be8def1bdc51a4a4d976a13f45c0470799060bec0a687069197293468c88ca8eef1dc43bb8616910b3d6c4748f58818b22140628bbb1dad03160628eec97773b7c7708cd91d9d2ede80b9015070627e46434bb3a1be233c870495b9142256a0dbc1b7052902be0fa80af03ed111635a891c887310cc222843919212ebe6b18a96975311d448b4a3f81460bb451f846d07e92e9e3478730974b2e0c6a28b78974717840be8276974317040f6878495c30b345704b9786fe2da45708c8696db30b43ab4b67984e216c60185f096c30dfc15e83fc8f633204613885b0f6224a43e14b4985e220b20d8cc5911f21b7c0d84b278dbe2332588c0ef15eb416c82e8715207a2032527c27d0ca209b22e5ca4f0b952b7e54883e51a06315c5924a7998fe20ec3cd87748ca7084c6438a791802088c563861080b3194c02c8c7c95bb023c3934ab38f722ed459b4aaf811a07d2548c38313ea321a49dc93b136117ce0a985f294fb110464849fb84fa032c13647a593f61e92529c90307d511560ea8454949b1a543b18724836b035c4d541af835e06d426a4a3594022b2c54845f38c4a17ca513cf2f046e3cc250dcc87077e32d41e04a0587ca2c424edc991132616ca4ebcbb50b55273e1368cc504e5) (q (ReplayFast.packedGroup 6 0x3f546418c851fd60d741064b5196a226d20cbc1970e3d33965ae88ce97cb176c5f24ce39fe632c2664ccc918f9337e5518981152510662428c788823414482984110832324265cc5ad1971336e155829285533d4420642a785520a9a66ac9e9069d332e7748c9c991b16242c14c6b872e31aa309c5950c251a463488c8c996340246504cab810e11ca352c6fd177d1a063528680979f3ce45e74ca38392072c1474c958dce2b82646c85913950db642c836c86030d541804c6b813a0fd25e7cff31e9a1b2c7ee4bbd8c3a43825bac89d0f052ce61308f0e961b2c345be4b2b85da2cda57ac935052529be130880093bb4144829841b13b928f639a850093f73f7c7f949dd94d228f24c7d009131b3284818435f9ffe0d7c800497793ba32820dfc1bf17e924e64af83c6926b321416e8355069d24b603a83fc922b08dc0028aec90773c3c41d47b1959e449c3d8483b9e322cac7918c8c903b40c485f9045020d152e6008bf482cf059c2a5480b9e9a1b2a3c0c2611e1e3c8a03ec07d0f011f6602c8a5318f91ec686b90eb102a2072097c12f1921180e57f8af90c051dfe171878c8ec316842c4857c8e6f0ffc239470b8fce328232ec7d90d910f1e4c583c681a3034404e81088ca7221c5678939126918ee616892c8c3b13dc27c82928b1b07b44e6450b90761e6c3be4509a066411457a8cb120b513ee655828e890330145de43b3807a00d21d8c3910886032c219434580b2044a19ec03d0efd0a1614284530b190cc6106880c85df164453742b3868a0ed4405826f86ba3f4a106c8091015073e0c6883282e71ab40a3cc3105662aca08fc85710b20a42075c0e101be0cc2054c26b015209b2021c94b167100ee284803b0a0e31e201dc03b0a6a321201dc03b00861b8c28480eb0dc2010a075cc7d0dda26aa01dc1c500861bb428585090a1a13f428380430dc231f45da86e313ea2a9c63f8af90fae073c135826d053e047c146827f04fa0dd46408c1312821ee44af8c2700b205cc59f8225052a1ec401d863908ae18ec641833501d61dfc14a82a500b231f4642839908e6197427d873718e20834385869f07620ecc0a3828e841b0a541768c81184e120432983ac839f1b8c4748d3104de09b4640829f038e1ee44af8c2706ea16ec50a822512ed010e553804281c731fc2ee898c8087071466581cf18fe010c46c8bbf190a14f428685090a0e142c27e89c918ae2b8c5bb8b7311d22ed44e780e318fa232c66f8c80839f332c57c81c518fe073c02188d911d2332c2868509139e27ec63e88cb18fe31f43eb850709fa142c2868509176a32144e48cdf1901073e29e8c84821f052c3c240e798ae1e5c5714043838a32146658043190a332c0738ccb13b63202073c33d19b5010e0218cdb1996039c63f84fd0a16143428480d7021e1a546408cd50c16325414f81cf0b75043e06b8ccb0a1a1424283850b09fa272457c853d18fe1f5c5da8c8119aa309c3dc8bcf0c15010e66585070a1613f463f8043177e083415286951902263c600810e841b332c0218b6b0a1a1424283850b09fa272457c8c7f0fae2ed4640898f184e1ee46518225167e053c106404398fe1f5c5ba8ccb0a1a142407380d70c3a09e4285850913ea2dac5ba850d0a0e13f44e48af90a72245463f87d7176a164417784b918e2053c288876118d6320427a8c270085336e62b8ae2867b1434284850b09fa039c6658c7f01ae336c34a8c811a9e21b43058c9503c60cf266dc53d0a1a1424283850b09fa272463f8bb50fae035c460837519962be46408d4f0f72257c1e3433d839e0cf245dc2af09690bbe6008bf51175039e66589f5176a31fc66587d718fa321429e850d0a12141c28584fd13922be41778cdb177e270c62b89931322338c07188cb19be3202071c27d04da039c0714ce38b7a2892177c1c705de32043548cde99b731f46428cdb176a31fc66587d70a7a143428485070a1613f44e48af913f6232c66f8c8099c318cc3b287cc99bf309c48187b919bb08943374cdb9996316463f856d190124be4a3892e99b31a3c31241b190da06c2071c0e30661335662c856c99a721bc15dc7b30575334663f86391726081a337c375052a19143374b3996b62ce2667cc7f10761e643d34b4b851609e4139470790d6330a087cc830b2212e40a6870708e6043c38f49118f5e2d74488420398fe2d2c3cd891104060c52665c1c51995233663088f71199333647889051291332e2838509139932563948c9508ae09f4073826c972f0e445cb4cc9823a044a663cc7f107e18cc33045e996b617a24c7cc5713ea2b8c4ed89be832f065c39147e79fd632146418fd506ba263a1fbc7e70f660fda662caa70e3d330e3598ba68c8f0e7434a86469983106c1498415a0a21054829483793de20da4eecfeb190a3f7c7f989dc95af2b5c3ab4a81a0a2414c20d8a810ba917de34785f6997f24ec2624611926e184211bcf2f046e3cc265ec3210c861914696863e997719041484a9d8f2e2b2c54e4c6b990629f46354cb98722154a48bc387122d32563e68c51047708ec64a8722996f018463f40438f722cfa015c02b008532d60c8871c96a72d4c5ac8c9299333264148462f8dd618bc38f4cb390b217da658c619204d00ce73082f700660a4a657c191052932ae23c867a97b7432c8698bda9033) (ReplayFast.packedGroup 6 0x24b67868c811e5225e2035c98114a901a663e8097125a1daa031c0630ed601d403583ba80c7018c03483ba8e471a6455387229a1f01dc03683ba99f71b846874631852226e4318437380b20dca655c2d50785307617583fe907708ac4118ed7199620ea5d1cb8f16f52d4e63e846901ae255a515cab714552c9e5408c168d933c6c3644af396a6437a353c6a70e612556642834919f60d3a3a7c74718fd1b2e051874f0211104e641843b082514561c1837b0f9507be0a7852883bf07bc0ef89ce84c308ac4118ed719961fbc130883b1e0a1b2c78c409f8916027c18c831f060e320c18d8c61132a1bb44f2805513f214544aa42df827a0b7c1a44adb829a13a425d4ac788da0dca4d3c68f15e510e647e890e836f18e4330413d86d2269a04fc43911b21bb40be87e1154e122c29e85d90a2e0d2c28f813d036d026604f8099096d2a2656384b8887310e40bc8c7c9477134c5e144398bb2122c21c8c79091614f44fa8a3a88730e440e285d704fa122c0be80cb17461464145829b08c2161421c4a43829a32aa51dc17d0a2e2f3456d498391f221b436849258642018235bc9f51511171e307886286cb2e7451d43618d1e0182142c5c7050908be1aa835b045d0d7e7978f310d6e08dc119836106c908d61458924845f08d411741b98372320a080ccb1183a0d7c0808237100d081e5758d20836f320c579863915ca1a541038661044e06da4aacca317351b4646c8b268a6705f42f0851682a3320c4c186d0829305240a8884c89e7173c873428791aa0a1a11cc4f30a6508d611c823505250e7635a839d129630c452147ab8b520bd2290c84b12a90a16290828483931fcc3a38cca82f317640608d3c82bb05e40e4815d021d1e463d587909a8301341ad8af69a7f11842194d3d82fa0a644414d399e721032278ce631cc204ac2784d3795fe2de2278c2f709e204b24aacff712a9034663e829901a134be1158d2e9a6b403442f4d33900e1c643834d31890a16b42bd48038e0e200c38c88069a5f1fcc6654b0d961a2de2112c225075934b657c85ba99c732043dc895f040b1c3410287c2862f0c5c3bf45bb9902309c3dc85bb142a257c102c1d1040930be2ea905a959332147f5835d19c5062e47b87eb03151d5e5648c2f120a1d5a03ec07d051d081659f8225040a0a52695c967149d24c657687a1800608da20ec41d0879109649884248317235c4ec4111812e0442096c12d1cc506060c0818b14a505860b087a088bf416c22f4d2986fe24624d0c50908bd079e4d086a28187030c0f34cc3934a3fda4aad00d12a913ee32784fa894b30942528cc29a071a546814a8998022a22693c7b912be20d442282949497398c01c8e6094571a545258a2a983b3fac6428fdf183a3fcc7e9835d196134962cf8c01169d348e0e285ec9a4324dc53a4d1d87460ea41fd4d178b3e30042bc48478f7208921d7c3af084d17b61bf85ec908b21144238c929a2b0c140f34d13856e1fba688d00d1865330e1c385ec931b26348184cb38dba39320fcc595011a07e264fd0c121a643b440a86b1083a10f451e88110b9e439a64ecfd318392c464078b10805700ac1474a8995d22a2264dc04b00dd322e825905e983b1b3464a8feb1011140687385008e0f3c1478c86c8845f307411789e8898b05a40af84c48dcb1b943834ba19e5e3cc435b8c8a8be330a42f8495b98ae276c560454f98ae153a426c01700262e823d2c15302b61e920d8c8d9036104be0a0812e8913056c437895a828b12240e08144885b21342164343868610b2427c84d109d31361a1884e883b16fc20e43af8b7e0eba42fcc9b10bd310e64d90369867326c81a40c5818a327a206cf5308192fe67758c9c97cb30cc6404b7f989a32124dec30516fd22d63cb89bc838f071c45a40d181a231f231dc9050c752c564f88cc28a17142c63f4a4d962a320a4cbc48517c9241e37c89068be705042f946bb8042007435d469193ee1a421fbc85707ed0ece3468cb2817f02fc1d9490d921a310a3f4c9830fd102f605e8bf8890f0d2c5264385890e0e121ccc05907310eb617683ac8a1314244cb4cbd80062ef22dccc8110d61acc47b85b88397072c04081f48c57190431541479862051a5a9cb5321c12e6e2c885788933098c24c4ab998c2337a048cbbd21d501f6048807c94772ae45cd46c994761b22278c4f309e20a4a5decbbd21bd201679c88048f4331f40b28cbc8d971e843654d0f95962eba686c5911a1707b42bc4d098dce1bac14842db990a11cc14982db069d341e2c78b4e9317188459441479316051a682c58f08ea155a681ca4b0f391fd613087f49a03315c54dcaa313022a6a67fcacb13722eba54ecaa70dc22a7267ec8150a0133d604081ec99e72bec4c88b78876f26441db4cf19862254457d8ab2975f2ebc54c4ca1990230c435a89030f721fc24aacc9b12aa157a17fc2ff08bd32568058ca08763176c1d8498d9fba338a466c7eb11991f9e82287e713191cde17587368e6b398c0958e608a031ac440885bf0e6a1074280843c98d711b4635412f82aa3252096ce61025a04ba676cc33184e30d2675c0a306d930d61c88c348d13437c870861709f213dc34442b38d460aca40fc24305121cf440f4ce989ee130263ac7df21ad0ec62308305076112f60f68c74896f12f468584b699cf))) (q (q (ReplayFast.packedGroup 6 0x97c132825b049a03ac63e86f50136320c5df89f91735026e27e80eb18fa033c0698c850136052c6bc409b84be09342c881f5011e097c132825b049a03ac63e86f51902026c37d828718fd13f60c58c8086f316d45e1428791ee3184487886911ee318455388d9121e1c7c435862d0f2e2b8201dc51f0076145a075cc7f01d606c464040eb84be09a44e6409b84d2097c04d89f913ea2e6a06fc08d17c2266a04dc09b04d2097c4e6409b81361bec0658ab9190631fc3f0851f06963184297409b8196030463e826904ca3214126825f0192031c27e859101be164406580c118fa09a41328c85049a097c06484fd18c21bec4fc8ab918fe1f8423c8b4f0546052c04d8aa901c2253454b81f5050e1e5c43086ff0e9a0de206fc5790b061a945f280df190a318437d80e11af231fc64088bf14fd037e06f89f518c22be455540df81be052c6bc40df98fe026c0fa828f059203aa04dc785120e29840fd81f50136037c64444fd8df6320c5df8ab913f22e6a261c58f0daa0b545a684c285f3264c17c449797de2fa463f8a6b19060c1c5058a0d18fe18945f48c7d140211b44fa8c871522176427e85ad0a6a0bac24b8c6b145227246ad87970546299a27eca0b141a31fc3128bf318fa2fbc5f18c81176a328c0e284fd19c6310227ec8f7053e0c1c4fa8c8715222fbc65188b91416283463f862518fa11b42ec8ce900b2204c3ac850d09fa273c13588e9026a0a8c01b862d14462d843d34ce9941a27d46438ce90d3e28a2674c26b0dfa04d415180370f2e2bc25b0c14f0da9040e0818b6099470bb41758c1285a70b4c6744089990e163c044488d911a22ca15dc921057529860a58017194616445964a419482321a0ffc1dd03fe298414a4d7983da0a3c23c877f85921dfa264c5ad099135de3e181d10e19065614a8027032a20ca6b9c645107e11f26b8caa319fd2dd63cc8b749adf26045c14d6d853e0a644b04d6b98623202008c0c9007a00425c1c7e118c219ea58dcb830c4a2c6c4c9867a97072bec4c88b82963718942da8b3c9377315c5058a0d006e18944dd4a5b8fae14be57c8bb5170104ee09d81390a5e1eaa15ac7d7176a2cf2141c283056915d61a5857518fd0cfe52d833e8fe332045f287b90fe124ce58d89329acf0a5449488ad038a07e26b2cc811862338a633c0a118cd295e0468a569ac317042fd4d5f990a11b41758bc893cf279c1494d5d976a0dd26adc34b0a3e19ea6acc09f18fd2b5621d8ad49aaf08043c14d5584fa259c13a416f8d6a05ba2a5cc2913de2bbc2a549cb8dae272c1de40758fae01d26a9c48b0bb231e26a8c77715e5353e6188c808f0f027c63f475b99061d6c3c3441399060c3c2094d4d98a21c9a6a0c045051d2496553868f124928265048c7e9a372fb46778ada83d32ed429a8ba483a707a40e987bc9a0725bc6404a9d98fa1b8456586049477031475e82f2830f0afc0c346318b6218c23d4c9eb1539136e0aa87a88023004426d483b828628ea20fc41f107506e60dc8c7e8203040464245f1940217c23c9c15b0f2533f62458aff176a31a24d6c9ad18fd333e62e89e495d7236463f493395d624ca563c85b0d7d126e5638c8488731b7c21c4149801e05220aec49b02b9327e6a08c8490ab340c643418b90aa062a459cc9f19f913160b584c4909b003c4264549976a15222fec5fd0aed1efe3df8c80912b2654667407b872e0764063807a8f37283444a43fb872a0fea365c29f0d950d9647383648dcb27c437241c9839231fa378c08b077918de5068636837f1bc40df4095816600bc04a46a7917a0a544a58ab48d0f1a1c353443191b23512215c2bd14350c5e68d8c868617320454283171a9a035c63e8c851302320c2158431061612b415188b3112a1e5a185c2e306151cde39b8c84862b1e6c18a47378e6e0bac1a84d4d81b603740f64cad88e61086642834f195a0d4218bc08f0856108418b8d4d1302320a18bc68f1a9e321421589810f2e320c15184ad05920c5a6a7c0db01ba07b26a6cc8705aa04126a5c8e911b209c23c9cc7f0c4a2e4c3c948a5990e0b544524d1b858e0ee2507c77305291e4e3c98a0e92e331f4234805714b91ea63d489708eb7346c3ad4ad99462135a33dc67b16f90ba60418ad884130ba41044d49990a150c02b8d211791351e63f88d90fa628826a2cc7f0fa629e234ec69d051d350e63e846d02150efe643844d007e0efa667c2ed0eb125ae3f0896a88ff1e5423f4b8d971a199a557c27d0b2a07145574a57838a16540504a518bbe315c2bc49cb94a2295c649407595ce01d24d6c8e1199d24ce4998a7483cf200c0f38806912b21c44e54635955a18d2449cbb515f226b2251c29305a2128a448c891112920ee41d880a89e728f467e889309e6204217dc14f05920bea533cc850eb2014445c828e85cf0b1c173455b832e156a03bc9f510b901b603680768fb7321c4fa87da822f00dc5b3411198fa045c08840b980e202e247fca0114cd23b647688ff0dad33f686590c121a62f6c8768cfc9a7b1d64690ccf70691343e2ef853b0cf735c45bd422d858e19ea110c221045a2cea33dc50f0efd0fee24e867a80eb2ed459e406580ea01941fd4c3d8f2e30f252ac28f0a1e136a4bccaff176a2e9242bc8570575136e51884da877b321c1de83ba80ef321c03b83bd1a1d) (ReplayFast.packedGroup 6 0xadc0e488b91e26213c4968c8103163c123a8cc811e321c6455c42cf856e393413e875116aa321c226808d1912165416783b897bb1ad46188bdc9b17062c6464d8985a21c22646cebd05e603147a28c4d19191d4607f8ae10ea217ca45cc00b1e2620a21bec37d11712d86434886b16c1323678c8c81001620ac41487191e0a3c425c2c5b516f1162657c899c847b1e5c5c2406598fa025c032810a83f7162411e81fa8e1f168464646c98e1e1b226c3caad0dda1f9265ac18d1969361623983291511137e26f87b5106a064c1e34d3389260bba4b5c9950a1e25ac64146c99a661b22526cc8305aa2932397cb890e5d029e053852689e742dc85f89a3102a1ac4279841c9123224451e4d8388ea24626c0c0c113550dde31c81d480fb0ddc03e4c958dfa1bb4135480987220d9a221cc951fd62022061c443018535fe4b7841717b102de05b8a1e914b321c22688a49a5b2ed46964d7d8daa321a6bdc54306dd35be64089030f661b4a6b4c5911a61356e63e8acb080d2afe43885f692ab2afc4aa4105990e02140824d4d98ae120267bc05f1a7d33a6183817d050d336e24a85d9038a25324dbc9b70e4922b64568c8094bf414452f9052929b0dfc4a6489398ae224a377cc83156e1bba656cfeb190a2144429826f1095105620d84150cc91d4e3a8875310590dbe642846106dd01e64b380788ceb191433a41b58bc206d2487cc8508d2243a637cc8505c6336a56cc1c9045638dc15b8e4b017a31bc1798cad19963b5c76781c9045638dc15b8e4b11d22b6446c8c7e95b3030414c8ad887f30ff41fc80a317ca1c3266dc3190eb131be63782e3190931be63f82f3195a332c76b8ecf039208ac71b82b71c9623a446c8c6f0fae03040e2852d142e067c0ce85df190a11b41a48759132a33dc33d8cb79726320a656c74718fd32261158e37089a023415b8e4b0182295c32a4c6f8bb207241158e37056e392c17988d9018226ac632cecf0e8e2f22620c8e111b23c147a2896d925a0aa239cc22912da009a105caad041516f62de84388de3135437882928c131ce430448db8a8e1eaa469c8d311b6324a1d3cbb517090e961d383a503e9140e4ca834b0a06199a45bc7e118fd0e36643838d116d30ae2c884850afd2fee3488aa718790ba61bf828f0b820ba2428c8511fd63fda170c5ad05c11abe35785b48fdf08ac3f74b4793d62d1a5f4c2f70e6a336c3514be398c2097a5e4ced719952aee64382bd15750d8655386e706c12e8e15b86e11c992e364c985f296c331843cb85b504bd1e36186878c969b2bfc24a8ab491eb23d42f348fb91ee23ea289cc850042008c2894b1f93f20e443e543018046007418041d183a2078c3024649811e1922575caf918c90f6e19083da8ddf320c31c86ee95af16b4242805a8373320c4c08c7f19062e4c0dc4701860e1c020b7c15318fa240c45a8acb02dd2b166248ab10fc92ae67938f3c955716b41bf87c4836f2e4c0db4aa98e6a2452549c66317452a463f28a9714061e5a539c6e30dfe35a40354a7193022e3210cc37f0431101e63e8903080d115662e8ae28373320c556863919a206e422a4a6795ce2ed459f49e5990e0dfc2ca83bc8a2711842894729954e1a6439449e3932a357a4ecc0ff154e264c1668bae93672ed44d9438387060dfc42e8c8686031354167830088d711ac648495595422eba4a6c5ad163d22e617188b8926701644aa44a79fd626947fb885113c6183c619904910ee0454443905f0abe2b3c86b90eb102a1ac41d78a3d1022439c86990bf01de416c2539044921f32141728bc8920f2364480c7e113b1235e14a89290d5a226246acc61154e1b9445fc7970fc921862b488cc886310c463f4713852216c449941b380ce01cc389406d990e06cc045806d01750c5e643808d0b2a0c5a3f4cbfb0eb91d5663e8769158a1d52253cfdd094d1f9654a8d6915251e1647e81608df730ac4808bb115ad129e5649030892f437c5ec84a71659017e63f805f092e232424589790da326444c985691901144e64283051959125e02f849718fa034c06781ec892f318437d8aeb144902ce3f086d0805b02cc016828e84bf1fac04dcbb516f1017e02f8c830136265412f8c85060e317457c8c7f176a2e9212fc25f04d22732217cafb1749017e04d842f00bd093655b851280bf017c642404998fa0124637405f98c21fac02f41ef83720a5202fc09b132a09a412f86fb092e026c4ca826904be1bec45f8907190e341c02f8907190e026c45f831904be0934328890f04be09a44838c871a0e218437d8c7f11aa289202fcaad14e6082c29b805f10c2235c3f2405f84be09a4683809b06321e1401686fb049a017c55682a317c200dc04787e90e7232da02fc28f00be07ba24bc94d132a29cc68384970e7d253664389e51399243e0468be0920f026c4ca826904be1bec4f289cc917f09a412f88bf04be09a439f8d06917f321c35289cc8f0b026c4ca86fb18c22ab454a474d972635ba2bcc58f0991026e04d8c870b3a15e2380c51f13911bfe4c08a708af309a412f8b4f18c21bec640856d18fd13f61a5851f170107be2ce81ef03e90a1e28f853d0a2d09965008cfa84b70ce4049825a8477353411d425b866a3144384872081d70b54380409b84ca097c12d86fb049a03ac63e86f50136320c55c86fb04d2)) (q (ReplayFast.packedGroup 6 0x109e005882887bb449c40b42fda24e2062077c08f0e6103663428a3b05e63b5c3f78bf91e1a06bc1548c3b1a22412482f855f159e435c7918c1b1fba3fcc6589031208a416c07790bf21a643b43458a3d001620a4427884b0c1e218c08a888b0d6203642df915a81b310f421380d90bc643ca06cc3dd176e036463b888513a2259417e896308e21cb436390f50b26444c36291068b27186c88f43dd87ba44a42c9913687bb2c4c8a083dd22ae17148a543118b6a0c42039c74b12d501b6033807300d903ae0758c868b0f0dfc2c346378dce18da0b7c141028605ba15dc15502b60aea2e6c4830e0104ee09b813a88531ddc21444518b9a1142289c51319092e9e18f8cca907727dc5d3437d86060df2008c00d00211fce0aa883a8cc31984642477784561fca0dbc1b718fd1dce30788728b3335443b9877688a314742cc8451050536c637687e1037136a622383c0872702741c948118dda23ea34ec981190633a46424509a19640f4284880d01de42fc86989a3102a1ac41d78a3d1022439c5ed90df21c236a45ca43d187a21a726cbcd97100d0b1e16384fa9b5f0e4c63e4dad8022298240ec70b1039225e81e8896980711841828c02912f225c46d90489b5740f443a886320921864813819299f32ed442348db99f2310a2e8c5d111b521161c78a5f10891dee731877b1cc130be61780ee9b532d7427c8a809093398c73087350ef62772422c845109135062c88bed094502260088c87089a0dfc53081490111144e16e851292d325a46a04da7831632026d2cfdf1591368e2c88d1a97db16445f64da185421e5a011cf31115a3cba010c02300422f52326c16b02da193200dc01900362f526cdcd9b01dd194e2af91270ca5348664283e51a42274a6bdcd7b1909364e45e89b29b0f0b346c948c9888640c2463c8c9118e19ea56ecc6115b908b646388c916f1005e1bf8017092208b23adc2d705aa1d6a633ccb118852b764c08d8693c32b7438243b99b12020e643844d01060ee2330ccc313c1064e7ee8c66831b064c0c686609b2b2ce43fa412598fa025c092810a98cf319c6ca4d9f829229826a4c30f087611924c6cc1b13190f0664382d50b1e0f0268acc8505d611b46a443b9990e0b542c783b896f7017c7a248b78a3e0d2c45b8b7a85b3050c0a982d8986727d45fa4779870e10ec68a47778eee185c3bc8af293c334444f08c32993b2b2464e48779fbe3fac4bb8ff32062310c82588770e22417c8308d4d8e2a40f48224659990a14d432c45878b42161c3e246ef8ea23c1449640b180be02c20f7cc7f0dde07ba62ecfdd18b92f0e02c8d4c850f122c143431185220c445e14be798fa0a645f34d9d8bb63612366cfdf0d99306623c84c8911b1f7c86b888c8b87309c2e14381870230625d8c89b08762a625b6cc5317622db266bc27519ae09c26cdd03d0a1130762d68c1c8c9b1934641835d19092f565ea8c8490bf33e442f4d998456319475f48d1851e23440a586da859f3b3c1674d978e9e29ba6cacc3319f33fac7f94a2d869a33e41a447a5945a1e926c4c011051d215664183551b11051e42a81469b2716c449782909b23088c10f879c8a670c6c29e85329b1f0a7c47e826a9b1b0a7c3374d8b990616c41268290999706144e045178bb2122c28b4bbb990a0d5c22e835086f3264c1bc87968f3f053c3cf858f18b5243e6428017002a25a4487423993d208bc11c422b8456332c5fc8bbb0fdd361606b829904d535e63fa880b0af535a675e82b69abf32143a58d5e9a9b015c4164c6b8b5a0bac635469b89ba1d6216cc2d911b21a6a309c5ad0c251966175846d0cb1288e1548cac839f31fc41f81cf14451d0e3a180268cb332143a58659051d34be3f78a6e99df11e46b4439380ae0e4a3c1c8ad0f052e9e3738ba68af73c6453744bb990618e4556854087ab12fc67784ba87930f241ea857a856f0adc6658bf91776344a646cebd1a250b3e1678ed717f2319475f8d12991331fc75e87471a5d22e63a882a8904f209c45c490194122e8c4148751120130ce8078c329887403c621485fa01e217a4d2d00d188521464d2885098cf26947fc484b9096214262ec84b1ff1103679d840c90173cec4054a3b94763c4262aca3b1e25002e51d800a818b03147884ba3818a3c4a504c0c50015200650488008fe72824787422b84561fca411c22b10450ade15b87f295b3319c643407d81aa01f255fc5e111d634fa378c6f1190d279e4f38c84864b0c946c2422d802a08b2143c307050d04ee091813a83ff07fc6434a618a1e35e2492c6f3124917d662e85f493fb27d46a640c3860a030a126c24d19051dfe181877e8af30dfc2bc438387220e0a008c309002115d628f857489b7056c26d483b90de20ea4f6c9fd157d0c0616e83008df7315437d400f801e29823c9c1550f25081e4f68206829305dc0a44425990e250c1668425052125b662b8981155a00dc3e548b9905222e2480c2a9068522e64b683428deb1f5c2a2cb9318ae26045bd42cf856e208a0e4cc8d1d7a0bcc06288b91902323475e82f3018a002c6c58f051e2220a4427892d03922b640628f051e220b3c7938f18859f03147828f11125a31840e282b71c9a23e45d1827d190a3cf420b8a2708e631fc632890100ae0a64434886b0f2e0b3c18284690dea067c2a248b99c96) (ReplayFast.packedGroup 6 0x198459e860f0b7e2e4c5c48b9119063f54385835d1fba225c388819118a62a3c75e81dd1206232c66e41dda06241147ea8feb1e0a38dc63e8e4d03ce339c4d0880d0e5a11641c78a81149610fa0c8c7d7176a16446408c7915fe2cf45c88b930f7207146768b3f108e124424984ad101231ec5538979133a26445468a85075a25644ae86c3055a197c24c83a103ba24e4013829f120620cc6a583990322237221ad067190210542168cad0c1e20ac385898119fa31e220ac2a9038a31047a289cd0dda318457f88cd078726745b040338b220e445da87eb18c223dc0e289cd0aae33b469b821b19c5006600c8033190e16741bf8b668067006401981c50af100ce813903d190a38dc4118f05018a140463f8c810bea3d14413892d055232b47f58cc310be19842df89f518ae261400c85cf0fae1d1c87990b71d9e2be45da8c270e7e296c5bc8fd50e160d2c4ca89db1fba225c8188c33132e1c448228bf720ce157c30d80330f722ed43eb890911ea2174561894880673af42428bed190642dc7828c7d1c9a105408390bf0d0a13cc5ca880d19ce0f0c3644019990a38dc4118f05018a140463f8c810bea3d14413892d055232b47f58cc310be1f5c3a38c57207a43cc85b8ecf21962be45da87b9184e1cfc52d8ca316f22cfc6418fd50e160d2c4ca8fdd1b56225c2c88711086a18645b682d506fe419c2af8c6d00322be46138c570fae2ed45bc89db0e7e320c16a899514b60d2c3dc8b3f190a328c2c489f5130a137c00b8d3318fa04d434f8a611a5a014414f8a5d0a9e0d0430e814d096d00668149031094e411486f810709f213dc2c586f100662e5400c8031101a3af42a78ce708da223221acaf9176a1ee461387d718ae2de44c8822512ba197c4ac85e513b62cfc423872f0e7e162486585f51fd640f487990b7190e409c619903117ee411421a802312de105c4678b5e886b14246138af90fae315c5da8b7913b630cc5fb8c850e7e320c1ae8a5b17223f5439790cb0bea3d143a3903d21e63c147678e3714f63af431d8a4b1e3234b448188f11c9a1a0c21f845f08691426833855f18da222c2848ce709be3d143a38f051d9e38dc7268ebd0d921dec35183990cfd223672586c889bf2a9c6138bb515f21f5c62b86e1120627b461e88cb09bd10d621a888c96db0c2c601428d851a27a25b3c1c5099108961128c12957718645408c8695533c1430b874f1575277e4b78616905742dc64390270cc240c42df9045022a17142af872d18da041c445905120a6106c1ee8a6910560eba42fcd3510be0d744ef41e79e0a38dc3f78a6f03cd2a060118a271501191e3238294914315ec206484998fe3af43a38d2e8b27228461945638ef62aa223bce4d18fa38dc4a98593208a40c46d288490d910f0e17b87351a81079e0f381650ac50c3e21d830f0bc2167428f848305aa00ec53b81850306007c045847707852ca614f8d4a96270dec2f08d48957729bc6818806809f111c02749bb826a182a459cb8f0b5522165c787d717011e4635188008d8b036c06e84bc8713321c1c481048b17222c45945639e0a201c55486c88abb2fbc5e2450190463662274c2f10e7d13863c88294888b26e451a44058ac615743e44083810631fa1dcc07b14c1055e0ab84e909c10a0e2c58282866731b4875881510e6041c08a90bf0d8a434c280409d9916203c2af88848107020c64089fd013904c66248332813b354c04181310bbe320404e869103c21e5c1dc8afb176a2e921dcc0830262177c640809d0d2207843cb8625042219ec48187b9176a10141cec64b0ff620e2197cacb088904c60e28da7065e0324098432f9b4e285a0d6cacb13d60e72098ca17018e1632044cb8f13762d9a03acb8f00e9020e6428083092612441dc8c83130233f2041c13115f2321c1bf8c8518ae020c44981308107320c0418089089a0b541978503066d04c658985c90ba63214643837f0b1e04c458985d90fae24fa098cc830106022422682d5009a0d6c01f832f0782148c0d68abb026201ba589cd29190d24264848ad116d92b3e060852c856310441588682947b43cc40a432f865e320a380cfd503261c02504c58f1a1527460be817f0cf525ae2c7849114a12596370806a91e723cc4848c9292c7136c14a409d9b4e31f4060829918fe02746418b931302258c2ef85d90cf60afc13e84d692c7369c63e80c1053213fa04ecc7d190a369c06082991b5e027400888e304fa135a11fc58f047d238e0bb8a6086672a944718332927f2e4c4c08d0e9113052423d4885982e178a398ccc31fba36ac7f981151962221c44b873090eb42fc2f147b1971e2e4c1a580b88e5b42dc39645e3a16e178a380c70b0f610ee60088c8708ea0ee22f1c5e31346205417e8701083920ae17e8bd916511f7e30d8b950fbd1ec681887b08edf0c643b747b18b7e411408a85c50f610cbe01f835b065d20a675e82b69033218c6888115102f254c3d8c8870abe1ec2396d0bf0e59194e4318953022a194a3efc60709e51cc61ee855f075e24fc17e472da16e178c4d1881505fa0ebc380c6b10d8f222c30d85cf2195181e85f85e2887f10fc82e860688b3416c22c46c58fbe2222342c7df21b1186e56788888bc72b3c86c45c5a09641822dfd04910e9164e824906088e32824415400b801620aa21eca091051))))) (q (q (q (ReplayFast.packedGroup 6 0x224c4c288471946320c7ea839906ba0c1c28f884b18fa39343078ebd0fde35e47ee81931b56036463f8bb519021f5c6438c2715f2211c1cc8c7d003232144498c83060e328c4fa8c57130a071414680d70b22122c1c88c3700fa11942c285a90a3202a453e40d9a0ce04547f58ac908ee157c636888b09163c640f38ce7101a366c85f89a305ea273c28b803b0a3209e413f853905a210445ca8bdb0d161ac41d7889121be1884278835701b2267c025823685eb122c2c883070a1a06140c1875917760d4423c8a6117860d642c18585019e0a7c2d484b519ad01f6183850d030a060c475835108ca1dfc03e8324851b1f4c6408c270f7221b447b8d77176a2be449c4033929631142f4401980320bd40e2898118fe33f44e6401985ea106400c8c81006631f448182f5038a2ed43dc8c3118fe1f5c6b986e1159626bc1e38aff139903d60d68320806700cc64182f50032321421b81c506fe1a7c2368d230ec20fbc2d48d0d06120144069865b069e03d41ab84b508960a34138443785ea1064643801908d210dc3eb8c7e886f321464080190f722ed464382f518fe10fc00c82f5190231fc71b88231e0a031428080331e8a209c49682a91faa212c813860f190e1c547868ecf1d7a1fbc3a38d79032621cc7ee80d7190a320c18290cb038a164487990b7053e240c1388e4d04f209fc78c81e7193a40c4645871119ce203c22f8c6d11160f741d7839108ca20242d482fd086e262a21fcb1d12c22f0c21f81ad073111a636e8e4d20ce38dc4118f05018a14040198f45104e24b41548fd51096409c307871505ea320487990b71e1a3b3c63f8ebd0e8e1fbc6bc8fdd032621cc08a846903ce3c62234cc870e2a409c64e90311916157c3968107101e339a21fc0d708d2320c18281c50b220e4423288090ec20fcc1f785a908820424146834e85b309fc4f4403380661d3463f42458d2a0b62019c0331906320447b81c518c20b545da8c7f120e21ac5b08b1b052e26741a58d331a0900ce64088f70032321c12284a305ea320447b81c5190a11a464183050fd62ed43dc8bc3006610fc615403399020bd401944a398c21bb455387e51632264c3348c7e848b00646408c870dca0bd420c8244887f136434d4245976a23dc3f587b9106a30c46788c7d0d6a291c36f86fb0eaa15a42da8bdd1272091445388af11a6324c6258a2485eb006464082f518fa0e9421f81c5090a12644a68c868933315c44087a8874b21bc6b742f585ea260400c8a01074a265c21f43a5978a1bd463f42f5887e12140e2856d1c6e208c78280c50a0224b421e8fd5109e320463f85f51e8a0aa442587d70e8e3214641835d18ae071421f8f0d1e323c8c00c8ecf0e2a22047f58c3b1a6a12648338ca51c9a0e9413c827f1d7a0f0c0f3880b1fbe339c4bb903311b612dc2518567090a16441ea82f5129a409a17ac4e50b9e42dc645855f0fae315c879880f06662f7c57c8bb50f7214bc25384cf16f21fdc4ca883517560a7c17a89e8874b315c00c8499194a39346428c8306ba38dc4118f05018a1404496843d1faa213c6408c7f0bea3d14154884b1fd630ec69a88810e2a1f5c3a38a01087e12140e285911e1a3c6479190f31d9e3af41e181e710163f7c67389772066236c25184b720ce322c2af8d1b0b9e42dc1ea8b2d074a28bc23990270096203c1998bdf05d626141a4456d929a321a284c0d70ef112de0a784a798ae2be45da87f30801128e2c884c88933265c21f42ad9e0a0834010801b17aa08dc15641b78fae237c41e81b6825304a46484459853e2f0a21fcc81003233c45da845915f200646408c29176a1ee459f884719e232142c881c518ae28042c487570b662b041318c7f0fae224c52d872f174a3594641834b17220a7c4788949098e2a8421f889319061f5c67885b315f230a45da88470f72035c54687791a96321c440829106f2136c3fb87ff1066075465787cc887f2ebc37e86e71a960a441bc84db029e1fdc3ff8833087e023c38181f7166a06543c48a451396321c2b984c288b331f41b8863d0b660bc4523443f8e3a32d4507443598b21bb42b644158946121c4f34029805223421e1cecf10910ed630b849711d233821d6cbf7143a26d403042ad85ee0ed200ccf051c6e14047868ecf0032164463f8747190207747a28d791d7a1fba0eec6ed18c223dc1568b97120e06464c98b6080333fac81e90f3216e321471b88231e0a0314280892d087a006420c8191176a321c8148619190231fc3eb841503ba10b4656866120ce183c2df895318f204542af8aff0e5a2cf40838b930fcd064600c859121e6321471b88231e0a0314280892d21962ed40c8837f190231fc3eb841503ba419c1568c7915fe2cf45c98f45216e186481e8c851c6e208c78280c50a0224b421e842d195a3fac661885f10c604543a38f1919023b3c6418fd50e160d747ee88970e62157c86f90e10e5a2d6c6cd8ce7073231f47268ebd03cd0e6655386e11206232c33742ad8dda318446c81c5119a155c1e141dd8fae2ed463c81c50d8a2bfc6018cb71679064686580191fd640f48798f051c6e140441180c5125a10f48138c7f086a31fc3eb8747204e2ed455380191fd640f487990b7190a38dc4118f05018a14044968ecf19023c643dc80331e8a31e40e2882705522bfc6768cad1986) (q (ReplayFast.packedGroup 6 0x40a4307903d10c604542e787471d9e3af43f78f0d0fea228461d8d1112a6157c30d859d05aa317c6bc870b2062411408390bf0d0a176487984f30ac215ac2b8856f172a180c56d801d101a392c06c42258032317c05782250b122ed457c8ba51322098c2de8f4484c742dc8338c87041e18641068fd51c6e208c7828247018a1404496884f190a320c1ae8feb10a640a4307903d21960aa461d8d1112a6157c1128bb50032317c57c8ba5132a296c1a587d721e61d1c2ce82d51e1a3b3c2b585710ade174c2e48c4f0db61ec475e814f088e1fbc6bc870b2062411419990e10c422d7413c806d1766320431484a6844b176400c420f98fe02bc00c8c5f0dc228d44ca8acb190e08346418a0115aa1f5c2ce82d5176a2be427e820f0ade01c2107c56b14ed07a63b2883f0ce902be63f80af0bea3202057c0190bb632041079067190a08346418f4500320acc62b8747015e43cc63e81e90b9e32141068c8306ba3f5471b88231e0a091c0628501125a213c7f58853055230ec69a903d1d9e42dc64390290c32344478c82a51d7a218c4a9870b012204542af8d9b101a1f7a0f4c2eb08da15842b5856f0ab2346c1fa80a3003a2fc441d8262803b0bac23683ff08e61f5c00e8503090e1cda00ecd41003a07a2107cc8105662ed400c8c5715f22e944c88995056a1f5c397820d19060abc63e8c85015e11b460989db1946309c3dc8847167e08944ac85e506722a9c61985610ade2fdc1ff8a3f0f8220ec10784a716be1ff43ff862319c90ce62c88af9190e1a7c1bf82ef85aa11b42b0856b002e0bbc1ff8a89051e01442a740af95f202ba131cb0706761bac07341e9809619941a4899503d102be63f82b30032315c15a82af04c632140578c7d0ad615646408bb5174a26543eb87b91102129c0a787f7097e20cc26584cf00b211b43ac42af86960ad463f426395f2083415980af190631fc3eb8c850032315c63e8bb5038a0ad427e8ba5132a321c2ce8c8305aa15ac2b785d3182a12c405c84cb09ca133c22384b5175601b43954247818a10f2057c019041a0acc62b8589140207145da8af9184a320c6408cf10f721d5c2d985910ba617242b7856b167e2fd41318339154e22045fe8b3105e20de429784fd19c6053c12388f10db60f5425c8c930dae13bc27a82d7055e1e740578c90867316446408bb51906321c63f82d50fae0ad45d2872f09fa338c5c889950daa23c405c814f098e0de43738ad4815f023c057430f9906147c18382d106aa0ce2159c5d90031087e1ef896d160e1bd2106c20d18fd08663bd89dc841b006401885d900310246726820d18f900ee85b86611fba254c7f9855f0bc631b485f888b020e0f74822841d20620bf4658881500360242018c7d7127d00a635980ee804b254455a4019990a006401d859d004a120c63f821f0432320c01485cd0a3e346c0c181850d76360c641851f05aa0c1c29a859d19020acc1c086f100620d6c57b42198076009410c889318fd087e64280190076009463e8357190617340c18185043d00a664182d5061e00a421d838886af00ec0128c7f11260862012c019004a354a17dcd7f0845009663f889300490a967828e370a023c3478c8f23086d009600c848b0049096e40387a115510096640802512061b8431e803b0032320c63f851f05aa321418387b9184e167452487d7176a2a240a78a4712be0dd43f9855509a60f1c1488947054a1aa412d8a770b4a346444d82fa85a70d5c148421f8d3e266a012cc7d190200ec00c8c8318fe17d46428307184e1234236869f14522be45da85c305da087c2478745026a00d401285070eb1087e3dc8a29176a2cfc28f82d50b3a29243eb8a8905a6052c09a828f0c162e9c14f8293054a24e2019c223043e00ca12dcc83052a0c84152847304b50ab637582ac85f70c8414a81db0e490bd6355860480530e1464184130b9a147c014412b98fa012c0958d428077006401d8d52836f236437688cd10d2235206cc70719cd00ee6438019190a00ec06c81b7190627d44cb8bcc836f07142c885cd0306061460c40d9990e27d401d8c7f0032321417a8c8105f60dcc641863918521f5c62b8b93130206dc06c8d01140e09345c385b317a62fd21b9c99700750bee6428019007607142c885cd0306061460c42f598fa27d42c88c6b190217d44cb81c509920e5451485cd139e320c4748325190618e462b8b931302281c32c82a31b150ace37089ed154e27d418387d718ae270c073898516de0dcc336420d83ce083206cc9f51aea2dcc0978a07067500ee57c803a80fb06b414a403b803200ec6438c8113da01f463f841101b22ed40b58398851b23a461c41479ae62ca4663403b95f231fc4498c8700fa006463f8c7d190222042c88c830fae00ec37180d70566039a01dcc810f7201f46128019190a320c1838bb5166e0bb463e848b18fe1f5c1468c87154e07144f7803b08da0bd201dcc87007609ac16b829f028d0ace1518cd305f604d2146cc7f05190ab637384d2841b3c1471b820d055a19341558a27056510de1e1880a882324845b8835792a2170a192c6e7134d036648187b9184e2ed43eb8a4709a624e203ecc810f72309c64389f51c6e208c78280c50a0224b4642801918fe0a347a282a9104e40f48658747204e42dc7868ecf18ae07143eb8af9176a) (ReplayFast.packedGroup 6 0xf5427c87b9068d083e57c8c8508e6328c1a74029803232140018c7f0b2215ac2b885d90bbe079c63e829915f2015c014810914ba083c12481bd08e608345da8ba4841f000c63e8029003231fc2b885d90bbe2be42968279041e31f414c8c8500ae042452e85c90ba616442ec85df03ce15844ca81fe841f2ed45d2420d932a0fc41a741ff990a0fc41ec8421047211ca014c01918fe17642ef8af903fe164463f80190ae217642ef81e70496280437e8c7d01a6033c64289db005229820ffcbb5174900a6151814b0f2e00a40fa41e799062e4c52d401998ae31fc00c886d0dda236447d41bd829a1c6c1ea40198006321400c8c57037a31fc00e8af9176a2e920dec003190a006463e8c7f05322be4613809d0322182c0de8c7d190a11b44ca80030532071402b860b019e034c53082a30292052c08787970f7602442398a65024a0d820dec0d303d906460bd88e2813b31f414c80cf072502465da8b2b084100762458ce88033315c6418c7f000631f40e2801917262be400e84351b39006663f8c83003223646d8401d930223ba00ccc7d000600645068a0b17de00740018c7d003228044fa8c870d3e2fcc5068aad038a309c64287b9129e05f44c080d30dfa273c5ff8a9511d218bc5728377073e1a8436086cf0d7a207c386401d9302094a00cc29917261bfc57c898111de182a001cc810032000c2ef8c85041a00742ec81c51faa38dc4118f05048e0314280892d109e320c1ae8feb10a616447868ecf18fe3af43a387ef0fea228461d8d350122176c370809d1af23d1421c886910d61e5c5aa8d30813b419c4818feb1faa30ec3eb81c521e6121485b8fdd0e1602740e28485194a184c643409da07a36ac44b8613022a157c64390270bc640c485f8d5d12c241146174091812223dc63f8019000600742ec81c5090a164430985ad1a62321c3e389f9192e064448340919e3232141068c8306ba3fac7ea8f051c6e208c0628501125a31fc3a38ecf1d7a1fbc78687f5114230ec7a28d790e1626947ee80030032176c8338e4d18fa091c42788531a6a00742ec90f30b22177c85b81e7012240cc0de8485216e2aac643902710ee1c5404e41bda07a36ac44b8d9b1342045443a40af9faa42dc0ff401d815e40f4642820d19060d747ea8e3710463c1412380c50a0224b44278feb10a631fc3a38ecf1d7a1fbc78687f5114230ec69a8019000617643eb85db003a1b845da90f320ce432c2ef90b719023c644818a47078635cc6ae81b7154e175446588630c2e045444383dd083a0bf440a90eb18da157c4a989a50e1635e47a28b61087106de86590b7190e40a430c8d1110e6254c08a855f18da178c44590bf07ba041c20e904505fa40c440a870b21d6277c40240af990a0834641835d1faa38dc4118f05048e0314280892d109e3fac4298c7f0e8e3b3c75e87ef1e1a1fd44508c3b1a6a006400185d90bb6007483385df194a40a468887d70e8e2ed487990cb216e3c146408f1906e2240c5238b611ae635747a281bd1af221cc38581152062322c2af8c6d0bc6222c85f83dd020e107440782fd19ce205455490ea803b320478c81b7000600642ed80af154e32141068c8306ba3f5471b88231e0a091c0628501125a213c7f5885318fe1d1c7678ebd0fde3c343fa88a1187634d42ec87d721e6419c86585df216e0f0c00e8fdd0e1636ac44b81150abe31b42f1888b217e0f746cd841d01220bf47a2881511b21bb447b90eb119a25845b082450c2d07fe6d58115207a3fac7ea8c3b219642dc7ee870b0e02225c81890df21c2157c8228b5d09f22c9c2f141b7990202bc38a820d1c6e3c142808feb18fe1d1c7678ebd0fde3c3400c85db036e3d146bc870b1e3242dc00180190bb6419c642820d19060d747ea8e3710463c1412380c50a0224b4427885318fe1d1c7678ebd0fde3c343fa88a1187634d44d28873022a393463e85d921e617242e990cb0bbe02448198c8b0abe31b42f1888b217e0f74083841d05fa205487590df0cfa13c417d40af990a0834641835d1faa38dc4118f05048e0314280892d109e3fac4298c7f0e8e3b3c75e87ef1e1a1fd44508c3b1a6a006400185d921e6176c83385df216e321c8148d11015e320478c9029190e083471b8f050a0231fc3a38ecf1d7a1fbc78687f50786007438590310c3242dc00180190bb6419c642820d19060d747ea8e3710463c1412380c50a0224b44278feb10a631fc3a38ecf1d7a1fbc78687f5114230ec69a8d1110e6045461887b90bb21f5c7268c7d176a43cc2e485d32196177c645855f18da178c44590bf07ba041c20e880f05fa339c04888151e8a43ac47b90df0cfa258402184f115da1972057d03d0c3216fc4a98c811e3204542af83c30bc6207400ece4d18fa38dc402856304c1000e00185db0031000e63f8c850032083464180af003a317c10787d70bb21b84571899500ee2b0c56883e5154e27d465285610ad615bc2ac8c1d1a3611cc39b854d176a01644188bb50ab215ac3eb8af90cfe296c26582af082a252462784c100062fdc16b81fe841f02bc00e801918be083c2ec8018841f162426f8c8081b3185c67088df11ce2bca00ecc7f041e00640578a11041a321471b8225003a3d142fa8c80803b42dc8338c870c323f544118f05048e0314280892d109e320c1ae8feb10a6))) (q (q (ReplayFast.packedGroup 6 0xb463f8109025200146418109024e000c63f86391726025455b8c8113da1894642831b02fa14f428b851d186e16a41c8848b0b0a11846418c7f172618e43708981037215043af88e90b460b5c3f680db01ba0a2c27d8363029601fc4264129800a320c57c8b930c72025464089ed0c4a1512016cc21139a164457f802d130204bc12941278dc22efa084cc8318fe01cc643859d0212320c4498c7e821330845a7898112f10406370802881a32b2c4b240b18f9a0a340304095990625fc126407f834217ba016cc7f19062d3c4048491092612b44c0802d11d22364202402d99062adc63f86390aca1a3c34a8625005901ce62b85df038a16445a78c8318fe260467e40459fd6202c2508100805b320c63f8b9319a207ba011cc8706fe022c20483ba8033340c5ec400580fe00640018005190a31f40398305072211b42c880570532017c5a981c50bb603440c88cf71012174413b876108820fb413c8cd4800b3af404a8f051c9a0adc7868f191e46321403f835d1c6e208c062892d18fe31f4016846d207a00642c8800300ae432c7f590b7048e419c00288d918c20074879874d1faa071414c805f016202740c8884f0212297442981270b92174c0118c3b1a6a033c0228c8518fe027416a8129132a143c5c1834b1a6504a61bf82d5190a31f402b846d0532017c52e8109013a06446308591126a2ed409489c106820fb44e3412998fe1f846408293029a2c343688810808b409c0578d110b7e045444383dd083a0bf440a90eb18da157c4a9905115760f24402849303da200428780450431049e642807f1e32001463f8003190200742c881dc80e7176c03940cf990e40a430c8818812b3c1472682b71e1a3c647918c811c6e208c062892d18fa34e420685631001008e86f90e10cfa2ef427a8127025100168338c8500fe0d7471b88231e0a03147268ebd056e24b463f802d003231f48658feb000642dc7a28095003a17242e988270552177c8798853000a000c6428095003a00c2002cfd5187634d4002870b1fba36ac44b81150abe31b42f1888b217e0f746cd841d19ce0bf440a90eb21be438433e84f709e20b14400825a800b3c1472682b71e1a3c8c63e8e370046306c4058005046e1cd4400407f990a0064001807f0bb631fc03988d91b6101fe78c8c7f00fe23646d8407f800600640168c7f190601fc55690671c6e208c78280c51c9a3af415b892d048e3f4c427863918fa3214236903d00ae432c7f590b71e8a01cc14c8d53055243cc6568c3b1726260449f822713a21f743f1802310be36ac08a80cf1aa643cc0e2906718fa321423685911fd61b8c1258ae1036600ea067ca5d09ae23a401d83251b1500ee64390290c3200ea03fcc850bbe3184039cc7d0532071404e858d00cb034c0bd860a805b321401680190b22000c5a981c50bb601ca016cc7d190a11b40018c85005a019463086ed003a31fc03f89950fca2e0c55380930696321c16a80ce80ff32140328003005a31fc46c805f18fa015c14c8a5d0dda01fc4c9899110c23202067c38d1a66143a03fcc850fc200746308add0dda16443f28b83154e024c1a58c8714ee2ed469b407387e60f8c2be401d8bb20072032c02d15ba320a016cc85005a07140018c7d0532164402b806514ba01fc06780d302962982032c20f190a00b40018c7d053200642c8805700ca265418480730dc6033c3f281ed154e024c64382d5172e03a402d4073837a0422032cc85005a01941ad80030032079c21080730032164463e80cf01a607b405a40e987ae286a05ac3e107de1f12032c20f190a00b400c800318fa0a642c88057016a26541848303044a000c371813500ca1f940a48aa701260a4c16880e9172e286a112c1bd021102d6016800318fa089405a8072837b02741f983e303da1f12039cc7d0532321402b81090ba617242c8809d032201cc13c84d6816b07142c88c8500ae033c069824b03da06f416d80b500c90896642802d0006006404a420f990a00b400c80030bbe02520f3c0951909008e15b8f0d1c6e3c8c60d880b00461e4204ac1c518fa0a6404e81910b1a034c3054065838a164406780d3026a28c40f68065021d00b66418aad003207140018c7d05321644642805718fe18e40168a5d00fe06cc37180cf01a6092c0a588e903da0a3c5d4871f0372000466c8c86805b31fc0018c7d0532025400c8c850006177c0168003003231fc6418981172612ec2ef81c50b2232140f3836903fe10820f3c00318fa006463f8c8313022e4c25d85df05323214107814918f202740f3420f990a04f414982dd084108362ec89aa812b320c4c08b9314e6274430585d9006100b663e829918f2027404a8493005a182a0ffc3ef07c215f20f3c491146226ea05acc8508e60a4c05a842080330064640410b8696296a03fc66b1332042a039c3f303fd01960a5807f07a900a655685371302082c129401998fe000c6428c7d00ae164400c85610ad615c42b785d90bbe2be40f380290dda0a642ed8269049e019457c825f0b2206f463e8299190a11b46428c7d00ae042452e847304190196236809d00ca083c4ca8073116e11540a58d7c8053000c63f8591003215ac2b785d90bbe079c57c8561190a31f402b8299044a31f4642846d005108962368065041e26545da8ba4841f2be4613820f029a) (ReplayFast.packedGroup 6 0x320478c88f913063c8c059886b10d21e5c463834b1a6601f434f828f176a0a5c2da822c80fb392c400840d1876033c65e81b680772f6440b4019805a321c16a8591004618648148c8506ba3fac71b88231e0a031475e822b1e8a209c429860f00e6176c8338003003a43cc49682a90ba6172400286e11e1a31fc06c90cb216e320478c8f2300323c64640802d190e0b542c8802306fe40a4642835d1fd638dc4118f05018a3af41158f45104e214c30780730bb6419c001801d21e624b41548f0d18fe03640028af9020203bc7ea8c3b1a2201fc15c869f176a0abc3eb8ca3065a2654177401980763c1471b822b1e1a3c8c0168c8705aa16440118619205232141ae8feb1046031441388530c1e419c001801d21e624b415480d9000a284486590b701a23f5461d8d1110e6045400c800501b2000c642802d01a2321c1bf906705aa38dc34f807d132a0c243f289c7012603a203ecc8508da015c85b902906ba3fac4118f05018a08ac41388530c1e321c30c892d05523f5461d8d1110e604546188f0d1e460b542c88023003a43cc865893500fa321c1bf8c85046e0d7c64f84210a620f4c6d48ba080fb306c38590311916157c636888b07ba107417e881521d62ef41ad84210f7202d457f80908033392c40080452062322c2af8c6d0bc6222c85f83dd020e107440782fd19ce2054403801921d500ee81e8863022a00c47ea8c3b0076033c00c8c1a80e7001403e8c7f01b201cc075410991f202cc434886b154e1b844ec8c3d0c5a18245c640eb8dc21f8446c81c7184216445a78aff190223e4059886b10d21e5c5da8ba480e7164403e8c79038a3214016849309222bfc0018c811e3201cc182839108c220242568ced0ec216a43e4827f04f227a421082ed156501ce7828e371d7a08ac7868f23000a164403e8c79038a31fc03981a1190a00b41ae8feb104603147a2882710a6124c2488003003a43cc49682a90dc2036450890cb216e419c65280b11faa30ec69a87310322202c6888801204e049c72540b19726260466f812f0cf627cc3124073990a00b41ae8feb1c6e208c78280c51d7a08ac7a2882710a601f463c849309222bfc001801d21e624b415481c5000a1b847868c7f01b21644643902905aa348c1bf8129024e183c01185a90b423c6483382b9021240f40ff807307d20f5c4ca83c10842111c1ac84b50e5501f603e8c7f000a06c4640407d800a1b840e28003190a00b457c8c7f01b2164403e80eb154e05243b2863319c202c4474814b0f92036c06e8a60829332140168003000a036463f8af900fa03ac00e81c50b2205243eb8c7e82931cbc0a48c8113da2a9c37088cb1212309c57c8a7b13b61e5c61984db06f21edc5fe8bf7052a053c4da822100c20cfc04788f3192607dc45487c282932ed45d24129990a00745b68bb5174903ae00e8c8716da2ed45d2407d8006001401680d918fe01f46428c811212309c78c86e1038a007457c859120ce03ac5538ae313da01dc4c889db01ce2b0c3128c3302171fcc3db872f17fa2fdc0a788f3136a324c3e1806111522b32075cc85005a0d747f58e3710463c140628ebd045624b412381491faa213c4298f45055230ec69a8003003a43cc7868c7f01b21644643902905aa005c688802300fe0ae4093810b1a6501fe7ea8feb00fe0254385407d99021b840e28c85003a2be42c88acb070603bc0758aa70932232c5a3886f0616136c3e488e919c201f2075c513190a1184182859101d604a41e9835b084103be64086b51402309c3708af9146a33ec37b89551322276c4ad8ab10e0a03bc31282910e5e0de40f587c10da609ec479414998fe000c642802d15f200743eb85448253164464386f1002e05244de40d998c2321401680d9060a000c2ef81c518ae164463c839108c220246408aff0922124c3b085a9095a1f2469f827f04f229f44f4853106a20bb463d40d9990a00b41ae8feb1c6e208c78280c51e8a3af4115882710a624b41548f0d18fe000c00e90f3038a04a462b85df0b22001486590b720ce1b7463c80d9204e183c0d985df18ae31e463f8d6319f906ce7ea8c3b1a2206840c88f231e3106863708aa711960ed20c8d03d0e62194c55d8c1a81b3177c62b8129000a000c642802d0dba31e4249849120ce31fc3708aa71196314c1ae8feb1c6e208c78280c51e8a3af4115882710a624b41548f0d003a43cc0e285911422432c85b837f1a46049c3b085a91e32392c79188011016330c69a80d90bbe315c63c8c7f1ac633f206ccfd50e6219f406c88bb092d04a60168c8705aa40a462b8003190a177c2c8835d000a28447f58e3710463c140628017004631843708d631e8a3c6400e8d2318f243cc24989bd20ce01cc81e81271c9620a4786892d104e0aa4429860f02123af4162412785321a7c09a81910c15042685b8c870c32218c08a902921963fac04a866112a6194c2af8bd90e5a057c5a18aa912ed0256782874f1af101ce5f28c8706fe32046428acb07ae27941e08085176229844ff8a03146e0a5c5da8c98805b320c039802d18fe354c018407380e6320c63f8af914d500b60e2802d18fe23646d8407fa16e432c6438619207a254c8149031208a117c63688630e220ccc5a18bd9177a162c0af801b172a2aa4198402d80e6320c002800318fe18e45c98109012a)) (q (ReplayFast.packedGroup 6 0x2be26982d2812f1a6466240958bc23612049c7771e45024637089a9192901de3498763124d00ee01d8c5700ed01f614d87aa807700ec03e8c87190631fc03b8d630bbe33f4683408b853228c4135408599021ab444f87be80fb31fc4708c830c722ab403986990c5e01f203fd03d0c320bfa03bcc8300ee2adc01d869918fe2384192862f00fb320c63f87930c722e4c6c540779906260401d807700fa320c63f88e100fe0ab4535407f9906082c556853700fd01de03b85d9190e0dfc2fd407f98fe18940dc407d80fa320c4498c7e80fb01dc6398c8680ef320c63f8b930fae260433d40738d1a16ba035c9810ab9019637586e70cc5018e456898680bb32044818d2c80a731f4565891a807700ec6418c7f0bb200c201dc00318fe01d401d8c20809f2f945a6401f8f2a007a026c8e911b2273a01dcc7f1126320a011c32116ae008a016c1351355008e5a88320803f1f743f9400789da0a4a002c3770c2d000e0018005000e007c0118c85038a05142c8854308320bac6778d310bbe014c69083828047001400180071a2a31f200fc01f132e001200fcc85000e007c00180050a86315c4fa8aa7028a008c1758d15130a31f403b89c31a4226540298591090a16b423c8d1b0e6d00a613c82d88047001c0028003003e315c6528d1518f9001e0028003028a320c00f8c850a86008c2c88485038a1064175899719de34c42d685df00a627e40ab8a9b130a0d24003813d0051008e01189970009008e00f89f51906000c0028c57179a26045e2802d028a321463e80570a86261404e8c6f0cb1007e002801f15ae321a00fc005000632142a1801f009a008c1ad804f190e0b5401d843b071228c40a284ad12d100ee0028003028a32140118c570a86007c026835b190e0b5402e86e105d6327c6908349132a143c54a8adf0075017600280230006345463e404f990a0b94181834c8057143c0154023800a008c56b8c86804731fc0018005003e008c0a28c830c722e4c6438c85070a01342a182eb06f6013c6bd8a2d051e26541b485410eb600ee0498104805300a463f40239906000c642801f009a00142a1802305d6315c2db834906d231fc014cc8313022e4c25d402398fa321462b8c83130211b4105801f000600140a28aad009a150c175809d0692357c02e810d0dc614dc274401f990e007c16a859d0046001400f8c870b3a121468d8c8509ce0c04149401f990e001456b802918fe000c002804f19062e4c31c8981155a12bc11382d7190e0dec6428005003e0e1400181450b3a0a3c042803b077623a426a82ab07b5013e642854300a60c741b74045874a3202014c01f1906315c370806b190e2ab40018c85130214541058537000a0bac0a2859d0a8631fc257862505ae06e4474803b008a0164029899b005101164e9874b043d00ee64381c3010a2b62014caad0dc2315c29b80290c4a2c1c318402d8dea31fa00fc01f190e0014242859d1555007e0028003003e345463e401f80060014643802d003e00ec5758c82807731f468a8c8318fe2e4c0e28145090a321463e8057190e16742a18981155a11b425784bb05ae2b6c1708a01007615bc031804e807731fc5c98c7d05321214642803b121e367406a897102fe352c0228a32809f0b7c1494045829e144201dcbc511de271200fcc87000a31f40018c85003a321400f8c7f11b236c200fc15d090a0834069801f026900b6002848518fa000c2ef8c5718c2051414c80651b05007e23a876e803309fc2254005803e001463f80d9003201cc2ed81091901007e642802d06ba3fac71b88231e0a031475e822b1e8a209c429892d0552036463f800300e6176c00e8019000a1b840588fd5187634d455388cb194a40f483390f3038a3c342c890cb216e3c64791803b1e0a38dc75e822b1e1a3c647918c81190a00b41ae8feb104603147a2882710a624b415480d918fe000c03985db003a006400286e101623f5461d8d35154e232c652903d20ce43cc2e985c90b22284486590b706fe18644318115003e242455386e115f22b8c4f689f51322276c31289bf0e5e2ff41d6401f808a42dc81e8c8506ba3fac4118f05018a08ac4138853125a0aa47ea8c3b1a6a186443181151e1a3c8c20b801f0116306c655870b1fba111c44b855f18da178c44590bf07ba366c20e8ce705fa201c40a880121d6392c3108097046201f2022cbd9009e221c4ca83dd01fe1f2c20e8a1305fa018440a874121d6392c15c8c6d100202542af804500fd013e85b8c85005a0d747f58e3710463c140628ebd0456209c429892d05523f5461d8d350c32218c08a8f0d2196000c5ec888707ba107417e881521d631b42af8953134a1c2c60d80951e5e3cc451382b9045e08cc02b846d15ee24d4298829317420af4027403ba04e34442df8115012202bc60d8abb082e00ea048cc8112122a9c3708af915c601dc4f689f5184e26444ed8ac301ce189408589be80ff3f7444b407d824202ea00cc07d18fe00640018c85005a007403985db000a03646408acb0dc2321c16a88f9016621ac434879716662a44463829701260d2c1c68d3314c101f681e9029190a00b41ae8feb1c6e208c78280c51d7a08ac496824718fe0064001801d0e9a3f5442788530c1e1f8403985db20ce43cc64382d50b22008c00b8f0d01b2001450890cb216e) (ReplayFast.packedGroup 6 0x419c56b90cb18fe23841ae8619207a1b8410a90290b8e001403a8c7e800b42dc08a8feb0cc202c42af821318da041c36380048433008c691820b98fa31fc011803b05aa082a002d0450386263c0df84a105fa3f540e38aad0c6a001210ac1e111c21b8455380ef0d2200e439182cd0f2e2a6449787330e7a17fc190420b98ae04aa0fbc9030b1e0dfc01d85570c0207643f882970d5d03561828c0301b6037406a84bc820b041463e41ef910e07362af81cc8067244401982948257296c1a58af9176a296c2c48ba517222e2409541cd98da070c0e382fd037f0ebc631841c82670e2c4b5407fa16e186481e807f043104ae3708991132a238410e803710ca1e5c346823b0ed21d9c10a890d037d04965da8ae7110902ee0f780ba822731f43b182f48203071c0588ad2819f1b3446440bba16e083a04bc491072a1dfa024c04919d61e5a024c995190a11b404e80488047008c64389eb18fe01d464081e1162e1e5c01c8afb00e733c4242895118622ed401d857514ea26cc16b84eb18e100e60f08aa71a1203bc108402398fe2ed46438aa7012e177c64081e10176320404b85db0bbe31fc0118c87154e23843eb8bb50d320a8437389f706da0d8409781970266028c4ca83e5190a012401c85d513ba2c7414f812a8073025c2ef8c870bb604bc0118c7f007604c4640885906c22a9c47080730d321b9c0cb836d014608a460489f702660f941218c8500722d941ae8feb0d02185c3dc80311faa419c0e68075216e40f43eb87471c9a409c7a28e3710463b3c6328c55087a313442985c7022a21f443d80cf11c22cbc3ba85dd05121f0a067d0cb110e070c20e82fd038e31b42af89531a2230ec1548c8d036500e63dc8c7d0bbe1f5c5da8b3d0e5e1fec6668bc3106a1dac4f18039019d02ee3cb80bb174901266428c7d00760a6402b8957009224d409280d31b3e0a4a05dcafb020216d204bc1c5190e025c604859f19021ee40118c7f18fa073409887d7176a2d3c57f849309222cf409a8b8910fa044c10f8c53190a089476780bb204e31fc0118c7d0fae2ed404b859f039a2d3c57f8b3d17263f547a28e371046320403a8493092232245d1843d189a3af47268c8702622e24604887d026a044c10f8c53149606bc154884b190a238424290cb0e322a9c3a38699083e10a40c98feb207a171c01d835d18a642dc0fb8227041508961128c7c845b12844a9855f042631b408386c7208a070c4c783af00360bf434481c682271ee455388e118fa0a841b0807301161fec41a8833053e241402c80390225089e8338599151e018204bcc7f190207846438aa70fae2ed41148227038a321c34c802318fa00ec5538b2318fe32040f082290f2e0734642835d0f7201d409888e10fae1d1c5da90271e8a38dc411841918f2432c57f8493092233f44bc87cf026a3f546298ebd19122e8c21e8c4d012e419c7f58853045a38dc4118ba30ddd08b61548c3b1a2208b41054227844e03bc166422d8176089604e808a841731f409a803b06ba42dc81e8e4d1e8a38dc2e3811512a6157c1098c6d020e1b1c82281c3131e0ebc25082fd038e1664731871d083e3144767809d14a9025e0f08c87154e089404b820a8453321c553869913ee1e2c11488e10d3221641168799113a21fa116caa70dce156c1b041cd80ea321c55387d7176a1a6457c8c05043a0cb44fa889313fa1f6c62b899d045226443cb83a110ca34242c08945039a1b0435c4219a08a08620ecc1d703b22982113ca870dd62a0c5c24225951e2a3404b8b308433041c107c6070d8e070c107841c83cf2f640f34213a16e086204bc21318f630d2011cbb5190e32043dc8c7f0fae23840f086e1154e1a4448481310e46025c3cb80ef0b6a0b341488b3d125e1fec190802316e9088659e8b7d132616d210fc8570801086630386c703860ebc107c2fd038e07742e790cb131106663b28645136e066441c420d8cfe347c1ba4109853e0422105c0ef0521082663f8b8f040904f6606813c82bb31f448186e102ba014c102cc7f004e0c5414a41ff92520a543d6889883ef30ec68889530e22221c0e183af05fa071c636845f208a31844c78f45179d07be63a888b0386107417e85eb038d07ae1ca820883cf071c17e41ad82ca05b40d641dda1da28f20e3d0eb1479070e87983dc837b183c2df41b99a6a218a0dbcd3510e506be3bb81ae83672ce40d741b18886310a0d0ccb1206503d63b280f4832315a4188417f861e187a09dc5d3027504f6624813c82e3176c284415d865e31f20a4cc53029104c65c8813082af219c31b413b853a04ea0a4cbb90ead04f65588b8b0eb9039e58b8c8713d62a9c63f88e10d3230440738b8f027a24ec33184c5023e0a440b88962827b321c60886108253321c4f58aa715de300444085f112b621bc5928a0705221e9455e41278c4e190417c41218b66152a08bcc7f11b228846a28cbe821b191c643406599be0194538410b94521732084cd4b1441041632584068203342407740e798fe238407340ef8c5a244a075c83d10821d0a074c9370b65039e3f1840e81b3238431c8aad00e501de354807681ab0dfc0ec85c103da0b8c45540d1875234741fe82ed18f5033e64087b9185a241410240bb908a1a0c4788834816b1bac31540b387ee045a058d03d0c32254a01dc1c50075)))) (q (q (ReplayFast.packedGroup 6 0xcac193835908550266642846d00760014183869f19b60dfc2ca85830e1e0df42d48a29139e2ed413f827900522cdc4cf82ed00b201445bf8597051e04fc14f810309a1024e438823c81172bfc574891881133154213407f9ad2315203bcd95004101ce2d98d2c804315ec405401b8042006c11b406992960812030cbe5184e17b2002c005000601d463f4049a07a1864642835d0371010e31981e8800f157c0034005800a062c64040399a6e36840f640238b6a01cc148400788c602ea002c00719022c5c6188005004600ec5da87b90292165403082d500722bfc57e8af915f616d43cb82f11a120a5c6428c7f024e05c4470862d15e22b144d6828100b201240218929052a1a4c0ea872715421dc40f280e316b21e8c43c887d11ae204c3d34039807231fa030c07518fd012601d844f099e133426585c10f8a17f45b4824107ca34f201cc0070046163c6408b1703c21e5c3eb837f176a00ec5d2832d18c62b5c6478cf1147228dc01c82111a1232145d8829703b20f041eb857c800f01a457f802315f22b9c02d85a91e32161c0308e4d000a320438c8f45007638dc69485c91d7a001c0498c1b0076008c002806915fe2b9c57c858700b616a469485c9000e3d1471b882300c232142c7808917461d44154890118fe00c47ea884b1d7a0dfc0e28a510e8e3c6464081e115f6342485b817120ce0d744708e4d0c3240f462e81b9022a01dc4018ecf1fd6128463380b100fe263c8148aa701de0122003c58f05aa001a044ce371911001e09685231512001c6274077804601a4573858f15f22bfc01d8005190a05c4833835d06fe31fc5288b4f00623f5436681b1016201fc0d08ce680d33d14640871900d2306c0028c8508da31fc0308e4d004600ec71b8bb500ea1f5c59e8ebd05aa0d2c5c88b8900ee2b5c34f8d3314c2143c02889351e32024c5f48cf9183e30b452540718dd603ba034ce371046008c002869f1d7a08ac5d18077038a0dfc7a2806900e222e40454069800a321401d808900461a7c16a8bb518fe1f5c59e834b1a662984028850f012e04d43a38c810f7238dc4118ebd04562e8c03b8ad7038a11b41bf80611e8a3b3c3f781b30552022c6318d230ec200645f285a918f62cfc1768069069e0d6c23989e9045e00a430e814d013205d405682708117022485b803b00460014642817120ce40f471b882305aa1a7c75e822b174610f47a28c7f176a1f5c59e8b931faa3134428835d0c3231740dc8115069634cc287807708da32040f08ba51fd626443cb84a11a12319c058807f131e40a4553836d1226028c22b83a301a1022603a8c7e80932b84024872280ef00ec6428c8118fe01dc04b802305aa216c62b80050d3e11b40f08bb50fae16245d284fd006e1e5c69989bf02ae298409a887b00a21b2c50a407783c20222038cc6302662824069808a800f0bdc39a8007025901866408023190a01846318bb503ee008c6408c7f11c23214095800503c200ec0b880611ac60dfc2c7811f01b201dc8148e3710461c6478c847120ce2b5c8658feb05aa0d7430c903d1e8a035485b8c69032e3f5444d8c4d00e2214c5ec8100832f035485b8023190231fc4708c85025600140f0803b02e201846b1837f0b1e047c06c8077205238dc41187191e3211c48338ad721963fac1ae86e10c3240f47a287b912061f5c63481991faa185c62688530203171c08a8887038606fc17e81c718da157c0588d1118760aa43a88c89174503663708aa70e460b343a08a9881ab01d463f406180763214011800518fe04ac0b8906715ae432c2c7837f1fd60b541ae88e10dc2186481e8c810e323d1471b8823041640a403b81af15ce42dc78c847100c238dc4118c810e32008c0d78f1908e22b9c85b8c7f11c23214095803b000a05c410580772052419c56b90cb1fd60d740f086e10c3240f47a289810f2e3f541d9868d189a29b40cb88531d7a185c2e3822b022a2e8c37788870552070c61d81bf1a220402030c11f0b6a1a3406c80611faa3af444d8c4d045601c44298ba30dde2f642e382a9022a30ec4438d1101a9040608082fc835f2ed40118c8118fe2384642812b007600140b8820b00ee40a48338ad721963fac1ae81e10dc2186481e8f451c6e208c5d289810f2e3f541d9868d14da065c30b81af00ea31fa0d7d0b71d7a08ac5d1843d189a214c2e38115110e070c0df82fd038e31b42af80b11a2230ec15486ee80c301843a08a948257008c01d82d518ae04aa08fc8e10dc217cc316873b035d01de1bf86e1007601dc485840b11360f02002c005004632040e68ad7023d0736011803b05aa31fc63e8c57025505be78c8780823f31f435a8acb162e30c43708bb502de240c089864319e216d408f884703fd06be4f089b6800b3d146408719000a306c63e8e371c96284475e80931e3100160028c7f006238dc4118e4b18fa28444148ba3087a3d147ea8c4d1902001463185db18fe082c814803b039a32141ae90670046186481e8075216e3fac2508853131e171c08a807f0162064c1548ebd035d082e0f086e1154e03bc5fd41cd98fe008c01d82d5000a318c0958c7c81ab02c40e6400580460dfc105800515fe2462002c21917ca31f45088e4b1c6e208c4148ba31d7a06bc21e8f45055210b464087190046082c78c80931836214401d8c8501aa) (q (ReplayFast.packedGroup 6 0x33e1d785df083902ce00585db016502ee0a08b48817327ec067826f131d02ce642800b18fe0ec46418981112633f463c404186362afa01cc0410ef900de2ec810a801702cc5da800b15f2315c0688c7f0fae224c10e84fd017626544c9803700721204640403998ae321c05c8a4d091600e205dcc8501662ed4068800b18ae2be463f87d709fa224c5d28307091602e44fa8481190102e6643844d05aa163c1bf80b8816731fc0058bb515f2315c459899301663202058c8430239022662b8b05160e2dcc2224083830a060c1638a2880ff0e54164878c80b7176460580bd145101265e18af4801732040c5800a8033114c29285c90505002e6408c7f1aa601d40054017972614ea005c00b14820342005c00b010631fc00b801915ae03aa00cc0170032177c63e8c7f00162b5c083401998fe354c00b8bb500fd005e63f8d530106039c0418d5318fe002c56b90cb0c320dfc81e8ecf1d7a0bcc3a38bc90112315485b87191e8a03448338c7d1c9a030468981b305520d0c02485df02de306c4288c8506ba23847f58cc30372045400b8fd50942319c058855f18da222c0e181bf05fa071434f8d2300321d8468681c70cfa034a00bc0171ac631f4060837f18fe1f5c2c78cfd0a22161c02d8a51029e16a40eb81d90daa038c02885250a46094466440499d9e3af41798c7f0e8e2f240448c551c9a344c0d982a9068631f40608ad70f722ed486587d7216e1134833812b1faa212c642835d08da036478c80bb1836317402481151fd6128463380b10abe31b444581c3037e0bf40e3827d011a437c87084f709f21952095c9811245049e23d8126801732040058c7e8237419c3b98c8b025503ae678811a8017020c6a98c87001631f4073c691120604c43eb8bb50f7207840738a47121235cc08d81f30f2e1f3c166892f01d619bc4948697180e1aa436c8c1f0ed9047608c811c82372ed43eb8691148e0842005c00b1aa6321c08d85df176a01fa093c11d0525046e20c8107001501fe0f08b170f2e10bc03f41079862020c3dc80c10fae071427f89cd053e20bc57f8d5d02e501fe58b8aa71a1222fa005cc870e323d140058c1b00fe177c78c80830fae2ed40f0812d017501fe78c80c11aa6020c3eb8bb50f7231e427f8aff053e02ec59e83eb106a39343a4873b0ff61fe4394400b9aa601d409385c90bbe01fc642813b01063b3c38c8f19001611b406080d106ba354c64381310e8e3d1485b811b020e0aa43a88c5517923af417941079fd640f48139067068632b433081bd022a254c2af820f020e41144c784a11faa2604491411b8fae41448298a6914c62ed43dc802701aa20cc41a8059120a185408d82b0824f106403fcfeb207a0344642835d1aa6020c3eb9027190e3d148658bb503c201d485b81270bbe00c47ea81c90942214c4c7800703260aa43a8812d00fd049e0688c851aa6020c03a90b7176a432c7f5903d01820d743eb9027190e3d148338c7909fe2bfc14f8d6d1d7a2cf458e85d505e62e4c63289011faa315442987510b8e0aa4093412d9c9a291c5fd4007a08a409c6439067037a171408a855f000e31b4083888b20a2414c20d81c314d2079c0df4127822a049a095c11503dd049e85b86610459047601f835b193503be18681ea81c702fc17440d981de31f2068cc8301a22604071892318fd034664080d1190e038c6a989f5090101de689807681a3321464180d1112631fa068c1271906260407180d1124631fa068c37f01823204228848d09161764068858700b6036418f8c7f0a32047406941279906049c4498c7e824f31f464180e318fe04762c7837f19021ee45da898112861f5c5c985ab19fa2df42da805b0d7e2f9408e411f92062f4208ecc8112060b02081c7d7176a0832080ccb31a2503be088845914b1039e3488a470b69038e6318c5718fe320c4c08cfd18f103662468d6081ab23c42f340d38b5231f42368051023a18543b580a30fe103460c2818305d102ee1678ecf18fe3af43a38d130f0102b663e80c117cd02166458d4d0b8901c606086fd194e31f2019cc8112062852011c94305210076004800500762ed46408c31031617640e2801d0b2a02b463e8bcb18fe23843cf867900e2316c28f848b0296077c62781851b0611d4682885b0bf202142668032803b00246408b17190e27ac63f80e703c200743cb802280e3001466d8070815b002465040998cee0582038c3f7176a00240a487b900e22b9c58b8c3119e2299c1e58d0909660bc45a282c3024e2c0449486930d5a1ef436c88f10b95024e23a82e680e3239409e4061a0a2414c1c78a5f0d0629a45318bad1a4d00d6478846e8037006c6cb401d954e01c2004c0050bb2001401d8c85003a0714002848b0126321c64087b906fe00ec64280970a3e1644610857900c231fc3eb803518fa2ed4004863d120623d452384d30aaa16ec59f8ac717d62fcc2d984c30006085c0a5846f137a1f2a049c1c5000a30846408099000a122c6108c7f19022ed43eb89f51a4a1224049409993fa000a049cae918ae2e3c04989be806b00142458c87190200ec16a837f0a3e308445185f5006a1a7c0018a491a66077c0f88313030a0f444f240358f72321c030837f000a00ec34f808b190a0c1c2368099093a127c3278a29026a01444e7860b015200d44cf827f053a) (ReplayFast.packedGroup 6 0x6e782801a801b003400a8d2a81171bf437c826c808b1bf437c8a16804b0094642804513020ec46414045804a32140228591038a176c63f8cfd11262d3a022c3b11905006e4c7801b0171010e0318c80804f22f401382950f5e1e0a012cc7f0fae00140128c8719b6176c0228009004a321c0218003012a31fc1c3808b038a1294073816d171e081204ac04518fa1b8404a80090c8a101c640404398fa1d8c3558a9c804b31fc01280db0dc6002402f81c5000a00ec0228c7d0bb6010c0b08ce101320a7c4748273059228a204cc02501ba001406d86e30012017c64281c5008a31f42ed816119c20a7c4748273030613ea021c0990012010c61280a9014a000c0228c7d132e02bc0b680e6815f040c14a4099808a31f400487630d562a72012c009008a31f401287630d562a72012cc7f004a000c0048207014a07140228c7d0bb6030c05787d10c1a0262061c04518fa029400180430012309405489970206039a057c1091ae5010e2ed80050086125465c4043814a31fc3eb804518fa00944958003000a002405480af176a081c0e285db01ae037406d864f122e010c0af80ea8087030c0b28043032a1ed4492829081af000c63f8b8f0152029401289d70fae011463e8009015e07142ed80d701ea129404a8a8f021503d60228c7d0006029405480af0bb6071463f8b8f0fae035c07580030012353c07340d7828e31fa061c0030012039c6b540af820631fa054cae7000502960028c85007605f42ed8286812300140be81c5012102565658008808b0e44022404f800631fc0738b8f14f1011602280250006002404a8207038a001406b85db015206d463f80af018603d46a58d19053e32043dc804f107e0c8c3be811308f9013e06180af008a00140018c7f01ea34642858009012a27ac052810d154e0714027411386c21e5465d40f5818602bc0228005001202544f580a5021a2a9c0e28003198e29e4027c8bd009d030e3eb8c7e815f011463f8b8f0005013e0278c01197d02a66428045001202544f580a5021a00145538003015231fc6a387d3117a030c5cc8b9d015e2c2c58489b116c632fc4768374815f31fc0228003004a02ba061cc7f0fa601140018d47014a001404a8aa7038a002408b84311802013a057c7d318c22e3c1d340a9812a01143c38004814b01140028b1300750256022800500762c4c6434053853e231427f4045872207142ed804509162e6c63f8c850186224c64140458b220e440e285db0aae2ed402285db0722030c6424045990626046348c7e808302940a683d4804b0e4400285d7038a002404a8c7d0152009402084950b4e15dc022863d0f2d01060548025012a31f4002800916ee2dcc5b780af061602a40128123026e00142eb8139046a014c0208c87038a09ac63f809f190902be64284670a7232045298c8f00b22252054cc85000a00ec28d8053132a14ac28b40258226321404a8c7d00a600142eb8009007632040578009190230c404a8c7d02260dc41858c8501ea014c00285d7038a00ec4ca8495004a29f40548bb504350096219802508b612d413640af976a04b40c080450c7a1734057412d82260c2c64280f5012a31f400285d7132a154c69f80050bae014c6428bb5001232046188371038a363c01d8a7d025a086c054412d932a136426e89c916ee250419483c4822700142458041190e03d402980050bae071401d8c85132a35642998b4b0cae29f422d830b086503d600285d7091607143874095800a0104643805301ea071404a811281eb05a463f87d70006010400285d7021a2a145458053038a00240968c870bae035c5538c0111fe24ec65f88c101ea08120b4c0050bae014c0e2800316ee057663f804d1441014e020810d000a05f40298a850082321c15f80030012057400285d701ae31fc0e280031442352c14f8c81176a257a0aec15d180224ec104415d800a175c0e28183030a0e6c096410d82be03aa07acb6306e9013e64385d7197e04342cf8d171296013c1b340538082321c0028aa718fa31fc0be82bf000600245458a8d06ca232c6408c7d18fe1ad43dc8903035a2a741918755004e19bc0ae80f5117a2f045d68d3b1aad0106185803b000a014c642843b0081014e642803b000a175c029849d093e26f2029ca7b007600142eb8c8502e2071448b8009151a0c2c0b488c100a6190c0b5417398fa1d940c683cc82d700142eb81c500060e1c0458009094a05aa0b7c003117a00245a0820312f905ae0028b6b000600140b5816d16ee08120b5c003117a002414a894b136632020b4c009038a176c0018a8b106e321c590899506160e1c01d843b07d210ca0abcae918ae2ed43cb88b282a727d45e641418166007209fc5f518fd04f66418fd506ba0724429413b92ce29fc1474077856e3b3c3a38076826b321463e846d0682296414941319482320a05dc1530175041e0e08be0814f1ee42cb40a5814a029a082ccdb190d000e00e800281d7321c00489eb154e0074001816902d60432012c009190230c42dc8c7d06e21b7c075801d00062b2c0838105117a230c0128568825b00142458b9a822700146ac8c848217044c0734107801231f447e805281d7002463e86df0f09039e353800881c71bb466740d395ce364a030c06113ba2f044af40d18ee6322c08a855f110e31b40e181c705fa))) (q (q (ReplayFast.packedGroup 6 0x282005c003190a32046138001000a27d40128bcd19060064045827d038a164462b800b011e021c040879b18fe007c4ca899313b61e5c19d80d7054629846d6805d12060aec3d984851a36053c1e787c308e628bc1ea81fb0466011c27180a50a99007e62b802513ea2a9c3e5400b93ea009462b800b011616440e28001000a09f40fa814f000632044c9801f1902276c4fa85f6803f1e5c19d8cd280172a9c3e5400995f2026a001c7d718fd0006000813f1901000600081410bb20714001800904fa285c06480c70016037c642400b8bb200040e280030012002c63e8045190e27d4642801f18ae015200fc001004a321c642853d0bb207140018009142e0324063817d0d4a303c641400398ae000c0058c7d01ea321c66d8001001631f401286f7159632040e285d918fe2e3c00f8023008a18f45994023801631f401286f701122b2c5008c810d6a000461385d901222c941328b3313b62dbc5bb86870aa205bc38b81728007009400081c5001631f42ec800309161a740228a348017002c01d81790001002e0008179190a0c1c011846d0002015c64085d90012000c012800b18fe17d4640400b805a127c62b812906fe002c2f7402398fe17640008c85093a0e5429e831908da015c17183530016027c2468c86801714f46c081c502fa01f401d870f0052273a000c033004e000c000805b18fe321404b88931905000601981c50bb2009c001827d009a09b40c2818308f200940058c7f012a13fc6408bc7006a16446138c7d0c7a35cc642800108f216442458a61176a019a000cc831286134c0278a291336008c27d8001190e023c16b80371546088c339404f99021ee46138015010201e412e80a30b4a308c031404d806a009c2c88003004a002c63f827d038a122c64080c10dfa03240638c7d0c7a321406f8023011e021c070804d190601040bf404d990e27d431e8c81184e250c55184d31b2200dc0ad853717ae109201bc63d09a6320448187b9184e24842d982911ae635dc27040238b2207140fa813b029e000404b892119061fcc0114035838a176401b8579190d00ce0198037020900ce3f58c8111ee21b4696402798fe32042fa8033190e013463e8c85006a02cc13e8595011a0714050825906fe176401380c9018e193c38785830b52013c6418285089a037403683bd077e0c1c073840301561ba2013cc810066321c66d804d18fa18f44818ae90f7200d40598aaf029e09f42ca808d038a09642448c270bb202546b980271162359c45e8b3b128e0a444a18130804f32045748c270172308c013404f8c7a320424489430522000409d404d8066321c01a8c85009a17d4640404d80b60b2c1fd4035976a3204026848900122ba43dc8c27006a00cc0274035967e014c482803480a714140ab404f99b6321a026c009004a28040348c810912055c2ec8c81038a32140198c8700761a7c041804d19b600245008ae90f72309c43885050dce1a1c029882102ba013a034cc7d06e22b2c3708beb152d014e64080090f72141448286e7140221c434382a1038a17645748c8500760c1c0198c87184e014c59f85c31606024c319804d0e420b0c6238b9d0fd1014e3dc844f171e28a402687d7039e01a4069403381de2ba46408025011607144fa848901d22a8c49e8b9f016a09f403f864902a200cc6408489180203bc07480b515462e7c49e807f02a203fc64087b90e2621c4282805311fd03fe13e8ae90f7207144fa8c270bb218f44388c8518fa30cc060805b08da014c04a839506320b8c1fd870d142a14fc1fc81bb07561ce2019c5b11b0e0a440d1800100b631f43e58beb0066018c0fe40b5973e24f401b8ae919021ee460089f50912309c0048a2b11020f2c38985b10faa02d410240e999021224641807f001222040ab407f81de09f401b8ae9038a32042448c270bb2122c5da87d7108e170c176807f00b6039c63e8d8d190231f4481827d0f72022c0e28c0113ea309c0e980e9017226e445881db126e07e43c740e9990231f4481827d0f7207146008c271aee02e40e986a903b622c40f181f90c7e19c432580e881df1adc64040eb81c207d2071c2c90e11024e0c281831452193c049408b8166007201bcc85011616440e285d909920e5c1ca80371302320a045c025038a17640458c7d01fe03ac641859109920e54071805a81d7022c63e80ff0182176405e80ef1452016c075888281ff022c63e803b0012000c6428207060e31fc0818beb08fe342407f8c808207081c01289f5106e281c2d98c8081ff2c541488af100b2126a045c1c5092a17642d6897502120094081827d038a17641ca83971452022c62b80fe821300940858c85092a1764502805918fe33a4084410b82a6320a084cbb50fae294c64041039952002207ac02518ae1bdc1db81211901019e13e81c5016602040508015053e01e42c18067190211cc3dc83ed07ce24cc41640eb990a095c14f85d9190221b463f85cd050e1f8469640e799ae2c3c0c1865081bb0e5418b40db81b61bb47a240db98fe3af403b86e11c99035e6008592819b0a7c47b8d5481871d1c63f40b999021ee448186a90f7902be002827d172626043a68aa30cf627443f187dd059a30fc0668c7d0532135a054c27d159d029622e846a813332043d682010f79025615f87d304d9014e2ef811f00a5) (ReplayFast.packedGroup 6 0x8e00e8591000a09f40e2800100062ed463f805d15fe2cf45c9834b0e1212ac01181f501f2287a017c03f0f7207d401780ed0042210c08e87d900dd00860f9883510660a7c1a2401b838a2cf41108aff0bbe00b200bcc65123d002613e801d003e0a4c00783b88003007400280030f722ed4012802b18fe035485b800b2196321404b85911e0a28ec83381c506ba3fac000835500ae0d6c2e985a9046e017403180291e322bfc2499027072e2ae459e8a610ca22e4c5c88297178e3f5409e80611d7a20d44b082f30ff21a24632891f1a7230ec6888045131e128406d8c1b1e8a2d8446640079fd632145da8001000a0a8400b903d01163c140e2802520ce006c85b800b219600841ae8c7f000600ec00080250bbe001c4ca812e800f00140108c850ba6015c04b82a1000e36b4518814b109a069c0d28af6800f1ee4642808b0036005c0108ebd0ba640f47f580071e8a2dec133801b000a022c0108c8500ae000c04b8c7f0b22002c15087b9176a00dc421800914a6016419e8af7003e07b4530814b109a0f54078816302ce1522004cc85012e31f423680bf023a036400f80cd0091001e78285df000a09f40018c7f006204f47ea85d300ae025c1ae8591216e00941508bb5007a0bcc062806d125a0aa461d800b219600044fb8005113611348138d11000e263c01c86f3175e1d4c7258077001100f64478a1f01ee01aa01dc05d00662bfc00880c9007a0c2459e8bc717260d2c51d8ebd1aba25847ea813d149a0bcc2ea902718ca171c496811500760d6c3448915009a3c64636891f1a72148201dc591038a00144478335095603ea01cc04f094100de0f9883518fa02fc0664021804a000464189810042177c097402180ba33f463f401b80ea31fa00bc01700ea31fa00bc01b19062f2c00b8c7e803700dc7678001190a00140458f0514760d7485b871505423fac78c85b91e8a030c13e81c5004a31fc00190671d7a0bcc0808bc91b2a06cc0108a6f00a6228466180171faa128463381b7022a006c813808d17c2143c061808b1e0a29bc0129067000a32141ae90b71fd63f542508c67036e045400d9027011a011c22682d5066e08fa00bcbb51302005c67e805c80373fac7ea84a120ce002c8658001011642dc642801b0082021486f90e10abe2d6c27b8c6d1262222c403803b19ce07745888988806f0a846428005004a16e40e28039006e02a4641817b02ee298201cc1c5004a05240a085910d6600044f88c3102b20a840aa8c850f72001463e89030de62b2c0d68cff1ae21ef46ad891d0c0a226c5528a9f1906010c0e8859b104a206c63f80110a4e016c14a801f0296021c04c850f08e62e2401c888e806f015463f402b80ea31fa013c005003a071407d400b804a002c6418c7f090a00c402e400b800a09f464280970b5a16440008005090a071402e80270bbe2da41cb898518fe019c001806918fa0304005804b023a0464640836b0c2a210c12a802b021e1eec5da88348017002c0458c850b2212142d68027072e000c63f8b6900ba177c00089950a1e281c097814b001e2a4c6d18a2e801701a463e8005190a025c0458591090a16b40138397000201742ef8b69130a002c02b81c505d60d3c028803700d6052c00780f901ee139c447806507a901a60028c85012e164424285ad004e0e5c0338c7f000201742ef8b69130a002c02b8aa7163e26542a68059176a320448180a6801707142e985a70015015e00c8591045e015c521805a80cf05146c4405580022a8c4c089eb000a1d3413e81c500d202bc2ef87c8805f03940754001800a00045208c82800331fc09585df18fe00146438c611ac602340e2827d00aa019c0998a4f000233f42548c8300e200bc52640018bbe00046434071990e023413e806708ea2292036cecf01862f22009c5d30a8e01f2006c0130019011e13e801d14ad00ee01d804680d7007409d4069819601c2033c01d020d00060008d2880c70004691405d800231e202dc01d04b9015e00e89d480ab00745574053925a209c511404f9c9a01da026c8870076071c023c047019d0076059801c808f000417e404580020342020c0010235001e0008006807700040e14037800233ba01ac0011aa500ce000858c805b00044e64029800215f2013c0010f89002e000857e8013263c2508fea8003022c00080050012321c046800b004a09f452b8107004e01ac045800900160004002827d190e295c0468107004e1bd463f40278002001413e81c5190e023464188a5089a0b5406e856f08ea28643288a4f007a00bc05b80fc80170714005808b000200140048c87011a164413e81f5029e14a2005c001000a00245208c8280130024641898118ae002c5c98c7e8017000457c86668013002c0008c57000a000c0048c57004e2be40018bb509f9002657c8c8518fe15140048995005221545da84fc8053000462b808b18fa07140018005017a321400489911326265463f8af9018200a4092802d0b2200040028041190215ac5e38072805b32046518073053e04d2014cc7d015a22246d640278002000c62b802715de31fc5c78bb51701009e2428001000a002c2c88d1b0052000c013402998fa0304045827d132a2604642846d10aa1994088800f00a20ee2013c00118ae0022011c5910956072c0f6401f84fa07142c8804119ea)) (q (ReplayFast.packedGroup 4 0x2ed40108c610e9a017c58d834b001600440f6801d003e071413e829904ee174c02b8019001e34cc08782d1031e049a005cc7d0016001463f8007004223dc6428001002207143dc801b006500866428005000200440018c7f038a001c3dc8bb5015231f4481800b0066006e0028003176a177c2e980311636015c1a580170546006628780e31b11005e148839d1169002e4c88afb16f2177c019400980ea31fa000cc7f00ea0074002827d000616446428001061226540e280070f722ed400d834b0012240c05d85b517c62de42ef805d0066124c0638081017a0e5c006818704e207f40148189015616a41534009803a007c63e80c108da02f406c8a611a660b4423d829301620082000c01d038a001413e8007190a1ee45da8591012e000c63f800100362e4c1a58855001200fc447802f029619440058005176a32140018c7f000200fc421811d18fa294c02c80f300dd002e0f98973004100260008005003a00ac63f90b71e0a321478c80230bbe174c01880091d7a0bcc00b8005000e007413e8003176a08841a5870905aa32147f5813d1faa00640e2835d052e287c224800b177a25ec310400b804a2ed400385b516f226448138feb003a08dc7828a3b0b223c6455c8d391876344400590cb20ce009c0a7814d032233047a2898d0089) (ReplayFast.packedGroup 3 0xd464081c50002320c001803118fd000e4c0802d19fa31fa000c0050016003c00085df18c20032000c00504fa071400e80010016031c00485910396053c007801318fe32140088015019a000c00f8bb500f611cc6798bb5000e2c6c3dc801702862bf40c88ba504ea26540d481ab15ed004e0058c85013a0002007c001190a004c5da800518fe001c13e81c50016031c000819b001e2c6c0ce819f000632143dc805715ee26545bc8afd15f602744818016801f177c6308270801700146428001001605dc6d6400b800a00240018c7f190a000400881c5000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88008004000000080002000000000080020008000000860100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88008004000000080002000000000080020008000000860100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88008004000000080002000000000080020008000000860100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 54, 59, 87, 101, 115, 157, 175, 206, 219, 231, 235] 0x88008004000000080002000000000080020008000000860100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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

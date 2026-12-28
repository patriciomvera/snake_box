import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca33462845)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc54831) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe21bc3384f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x12222408809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1a224446889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc4581300)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21e434867) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023e4748b9)) (.fork (leaf 0x15629451883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1e63ac728e3)) (.fork (leaf 0x11e23445883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x11a804)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba3646a855)) (.fork (leaf 0xf21d439835) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1622b41882d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1da3945686d)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x10aa13) (leaf 0x123816)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d236464889)) (.fork (leaf 0xee1bc33827) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021fc3783f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1be35c678c7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1a233464851)) (.fork (leaf 0x10c16f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d62bc5582b) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2744c895) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xcbd9031e)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1de37c688cf)) (.fork (leaf 0xe21b43582d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x10b13f) (leaf 0x5602c)) (.fork (leaf 0x1ca2b452825) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e2444788b) (leaf 0x126645274))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xbcd722e2)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be3646b857)) (.fork (leaf 0xee1cc33857) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x20238440861)) (.fork (leaf 0x1de2fc5782f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f63d4798d3)) (.fork (leaf 0x17627c4d88b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xdb5af24a)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a232463889)) (.fork (leaf 0xde1a433827) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17e27c4d88f) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61ac2d83b) (leaf 0x114621440))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e22c456891) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a233c66891)) (.fork (leaf 0xde1ac2782f) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xde13c1780f)) (.fork (leaf 0x1762b45588b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1f63ac658ab)) (.fork (leaf 0x16626c49883) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xc7d8830e)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2744688b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb7d68236)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1d432835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xba15426845)) (.fork (leaf 0x1622bc5388f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de33c5786f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe619431843) (leaf 0x124818)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1298a2))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1822844f891) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x18624c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x1ea3cc728e3)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb212422809) (leaf 0xda19416825)) (.fork (leaf 0x1622b44682d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x122814)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de33c6584f)) (.fork (leaf 0xe21b42682d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2402803004003004)) (.fork (leaf 0x1722a453889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc0d7a2f2)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ee1dc33837) (leaf 0x134838))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ba2f45089d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xdd5b3364)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd219c31847) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1be2844f897) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c4568a9) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xde1ac3382f) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1de3ac5586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc658523e)) (leaf 0x1822e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1da3746684d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1662ac51883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e6394718c3)) (.fork (leaf 0x15626c45883) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb5d64234)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3746a855)) (.fork (leaf 0xea1cc2a835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc558a7) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b22644a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd55a3246)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x19e3346584b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1fa3746689d)) (.fork (leaf 0x12622c41803) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1b235c6a8d3)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c436869) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf616c1d81b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2744a815) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xcdd94242)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1b43584d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x6d05a)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19e2bc4888f) (leaf 0x128649276))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3646b857)) (.fork (leaf 0xfe1dc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f63dc79873)) (.fork (leaf 0x17a2744d895) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xdc5b1360)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 12 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b232462889)) (.fork (leaf 0xde19c31847) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1b235464859)) (.fork (leaf 0x1021f43683d) (leaf 0x115623444))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a233c64851)) (.fork (leaf 0x1de1bc3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13a2644a893) (leaf 0x133e604be))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xc9d8c240)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be344678c7)) (.fork (leaf 0x1d61ac2582b) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea39462865)) (.fork (leaf 0x19a2b44888d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb9d6c236)) (leaf 0x1ee2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ea1d432835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde19c27847)) (.fork (leaf 0x15e2ac5382f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023c4748b1)) (.fork (leaf 0x13e2744d81b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xd8daa248)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ba344668c5)) (.fork (leaf 0xd219c32829) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x14227448821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19224444809) (leaf 0x138840))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xb1d5c2b6)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba35469855)) (.fork (leaf 0x1e61cc31853) (leaf 0x105603262))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde19c17827)) (.fork (leaf 0x1da2b44682d) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xd1d9c244)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x19e31c4784f)) (.fork (leaf 0xfa1b42682d) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x11620c05803)) (.fork (leaf 0x1d22a452889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x16224447889) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc2d7e23c)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee35c63897)) (.fork (leaf 0x1021e43a869) (leaf 0x110619430))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e638c698b3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xdf5b736c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae324638c3)) (.fork (leaf 0xde1a433863) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4d897) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c6a899)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c457891) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfe1bc35867) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xca13422843) (leaf 0x15222414809)) (.fork (leaf 0x1762bc568ab) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1a228448889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11f80e)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3346288d)) (.fork (leaf 0x1d21a433829) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x15629c51883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d6394718a3)) (.fork (leaf 0x15623445883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb4d62234)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235462855)) (.fork (leaf 0xea1cc32855) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x720dc1a833)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b22644b889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd45a1246)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d633c668cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4e891) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043e879) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1da3ac668cb)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e234466891)) (.fork (leaf 0x1021c437869) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13666527e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x121892)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1de3446788f)) (.fork (leaf 0xda1ac3284d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x5b036)) (.fork (leaf 0x16e2a4538a3) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e27c4888f) (leaf 0x13b846))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbdd742e6)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b235c63897)) (.fork (leaf 0xee1cc2b837) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xde1ac33863)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1422744d895) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xdbdb035e)) (leaf 0x1a631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d232463889)) (.fork (leaf 0xd219c23827) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23646a859)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1e22c456831) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc3382f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62b45588b) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1a62cc49883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x120810)) (leaf 0x1f22e45a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x15a2744888d) (leaf 0x13a844))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xb8d6a236)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xea1942a835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xea1942a845)) (.fork (leaf 0x17e2c45782f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023c4768d1)) (.fork (leaf 0x13e2744d88b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd7da8248)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21a433865) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1c22844e899) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13224444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb0d5a2b2)) (leaf 0x17a2d4598a5)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1e61d439833) (leaf 0x131832))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1941a825)) (.fork (leaf 0x17a2b45282d) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd0d9a244)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1be33c6384f)) (.fork (leaf 0xfa1b43282d) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622a452889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239464869)) (.fork (leaf 0x12223c46889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x11e80c)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x106a0b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1da3345688d)) (.fork (leaf 0x1822c4578ad) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xdedb624c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1151c7)) (.fork (leaf 0xee1bc34867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c64859)) (.fork (leaf 0xf61cc3583b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822c456891) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c2344678cd)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xca15424845) (leaf 0xda1341680d)) (.fork (leaf 0x1762b4558a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1d638c6586b)) (.fork (leaf 0x16625c49883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc758723e)) (leaf 0x1f22e45a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61b43584b) (leaf 0x12b826))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f63cc758bb)) (.fork (leaf 0x15a2a4528a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13a2444688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb6d66234)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea35462855)) (.fork (leaf 0xf21d42a835) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622bc5582f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b22844c889) (leaf 0x141852))) (.fork (.fork (leaf 0xd619431843) (leaf 0xd5da4346)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d63346588b)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1822844f899) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x18622c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021c434831) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xa212423809) (leaf 0x14227c1081f)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae2644b893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xced96242)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1be33c6584f)) (.fork (leaf 0xda1ac2682d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2102202402803004)) (.fork (leaf 0x15229c52889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e23a472869)) (.fork (leaf 0x19e27c4788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xbfd782ee)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1be35c69857)) (.fork (leaf 0xee19c2b837) (leaf 0x10e615266))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x17a2844e895) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xdcdb2362)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b234464889)) (.fork (leaf 0xee19c31827) (leaf 0x1288a0))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23646a859)) (.fork (leaf 0x1021fc3b83f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1da394668c5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1c2344668c9)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xee15c1b817)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1646c1580)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcad8e240)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1a233c6388f)) (.fork (leaf 0xe21b435865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x10813f) (leaf 0x7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15a2744680d) (leaf 0x125643484))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xbbd702de)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21dc33837) (leaf 0x1338b6))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1a233c2884f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1762744d88b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd9dac248)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1da374688cd)) (.fork (leaf 0xe21a433829) (leaf 0x12a824))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1c22844e821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023846c8d1)) (.fork (leaf 0x19226444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0xba15422815) (leaf 0xb2d5e2ba)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1aa34c62855)) (.fork (leaf 0x1e61cc29833) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e27c4b817) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd259d338)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x14620c11803)) (.fork (leaf 0x1d22c454889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f63b47586b)) (.fork (leaf 0x14224446889) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc357f2fc)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021e434839) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822c4578a9) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e634c59873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145683286))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xdfdb836e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e324638c3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822c457891) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc3382f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1322240c809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x1f63bc758cb)) (.fork (leaf 0x16228448889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc4d82302)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ba3346284d)) (.fork (leaf 0x1d21a433849) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16629451883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d6394718c3)) (.fork (leaf 0x13623445883) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xb4561234)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b235462895)) (.fork (leaf 0xfa1d439835) (leaf 0x107607262))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x123896)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x19e334658c3)) (.fork (leaf 0xde19c23827) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x14227c4e899) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1c23746689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1a233c668cb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1c234466891)) (.fork (leaf 0x1021c43786d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x13f84e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x121812)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be3446784f)) (.fork (leaf 0xfa1b435865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x10ca17) (leaf 0x5702e)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1596ab292)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2444788b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xbd5732e4)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xee1cc33837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xd219c32863)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f63d4798b3)) (.fork (leaf 0x17627c4d81b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xdbdb024a)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b232463889)) (.fork (leaf 0xee1a433847) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1c23646a899)) (.fork (leaf 0x1f61ec3583b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1622b448831) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xba1540e815)) (.fork (leaf 0x1d62ec568ab) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1a626c49883) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xc8589310)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1da39471865)) (.fork (leaf 0x19a2b44688b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xb8569236)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d42a835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xda19426845)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023c4778d1)) (.fork (leaf 0x13e2744d893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe619431823) (leaf 0x124898)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba334658c5)) (.fork (leaf 0xe21a433865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1c22844f891) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be35c6789f)) (.fork (leaf 0x18628c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1f63cc758e3)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61d439863) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd212422809) (leaf 0x15a29416825)) (.fork (leaf 0x1da2c45682d) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x122894)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1b43284d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x640a813024043084)) (.fork (leaf 0x1d22a453889) (leaf 0x15ceb2294)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23a472869)) (.fork (leaf 0x19e27c4780f) (leaf 0x13c848))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc157b2f4)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc568a9) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1f63cc698b3)) (.fork (leaf 0x17a2744a88d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xea19422825) (leaf 0x12681c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xd219c31827) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be2844f88f) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23646b899)) (.fork (leaf 0xf61cc3585b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1622b454831) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1de1bc35867) (leaf 0x12f82e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x13a2340e80d)) (.fork (leaf 0x15e2b45582b) (leaf 0x160eba572)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f63ac7186b)) (.fork (leaf 0x16625449883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc6d8623e)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61b435863) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e6394718a3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb6565234)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea35462895)) (.fork (leaf 0xf21d432835) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2c4578ab) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1722844c889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd5da4246)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d6334658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x14227c4e821) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x14622c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c436831) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1422741081d)) (.fork (leaf 0x1622b45282d) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13e2644b893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xce595242)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1b43582d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x72064)) (.fork (leaf 0x16e2bc53827) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e27c4788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbf57723a)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235c4b857)) (.fork (leaf 0xfe1dc2b837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x2023e440879)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xdcdb224a)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d232462889)) (.fork (leaf 0xde19c31827) (leaf 0x128820))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23646a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13683c))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ba354668c5)) (.fork (leaf 0x16e2d459893) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc2782f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762bc5588b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16a2744a893) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xca58d240)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1de344678c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12c828))) (.fork (.fork (leaf 0x10613f) (leaf 0x85)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x125643274))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xba56d236)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xf21dc33857) (leaf 0x133836))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2bc5582f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762744d893) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd95ab248)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1a23346284d)) (.fork (leaf 0x1d21a433865) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1822844e821) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x116a2b)) (.fork (leaf 0x15226444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xb255d2b8)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1aa34c62895)) (.fork (leaf 0x1e61cc31833) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd1d9c336)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de33c4784f)) (.fork (leaf 0x1da1b42682d) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12620c09803)) (.fork (leaf 0x1722c454889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1a224447889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xc357f23c)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021e434859) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622bc56831) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e638c69873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xdfdb824c)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ae33c648c7)) (.fork (leaf 0xee1a433863) (leaf 0x12781e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17e2844f897) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622bc48831) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1ac3384f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x19222424809)) (.fork (leaf 0x15e2b45588b) (leaf 0x1606b9296)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a22c448889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11f88e)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x19a3144684d)) (.fork (leaf 0xf21a432849) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16629c51883) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d639471863)) (.fork (leaf 0x15623c45883) (leaf 0x139842))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb5563234)) (leaf 0x17a2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba35462855)) (.fork (leaf 0xea1cc32835) (leaf 0x1328b4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e23bc678af)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce19431843) (leaf 0xd4da2246)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19e3346588b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f89d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3746a89d)) (.fork (leaf 0x20220438861) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1de3ac678cb)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a233448851)) (.fork (leaf 0x1021c437831) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622b45582d) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xcd593242)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1de3446784f)) (.fork (leaf 0xda1ac3282d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x6a054)) (.fork (leaf 0x16e2bc548a7) (leaf 0x159eac556)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e27c4888f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11d80a)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235c63857)) (.fork (leaf 0xfe1dc33857) (leaf 0x10d613424))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1d239434865)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1f63dc798d3)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xdc5b124a)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a232462889)) (.fork (leaf 0xee1bc33863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x104a07) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e2344678c9)) (.fork (leaf 0xde19c2782f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xce12423843) (leaf 0xea1541a815)) (.fork (leaf 0x1762bc558a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d632c5586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x120890)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d2394628a5)) (.fork (leaf 0x19a2744888d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xb956b236)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ea1d432855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe15c27847)) (.fork (leaf 0x15e2ac5388f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023c4748d1)) (.fork (leaf 0x17627c4e89b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd85a9248)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 11 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1ba3346584d)) (.fork (leaf 0xd219c32849) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1161f7)) (.fork (leaf 0x1422744c821) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15224444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb155b2b4)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b2354698c5)) (.fork (leaf 0x1e61dc39833) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1da2b45282d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x140850))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xd159b244)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1de33c6388f)) (.fork (leaf 0xda1942682d) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722a452889) (leaf 0x15d6b3564)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1d239454869)) (.fork (leaf 0x14224447889) (leaf 0x12be50278))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11e88c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be35c63857)) (.fork (leaf 0x1021e43b839) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc56891) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63cc59873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144681286))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xdf5b724c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19231c62889)) (.fork (leaf 0xde1a433847) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23d4798d5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23646b899)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1622bc568ab)) (.fork (leaf 0x1822c456831) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1d638c5586b)) (.fork (leaf 0x1a625c49883) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc758730c)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b43582b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63cc7587b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11b806)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1aa3144a855)) (.fork (leaf 0xfa1d432855) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x20230440841)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b22e44c889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd619431823) (leaf 0xd65a5348)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d633c658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x129822))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1c22844f899) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1c237c6789f)) (.fork (leaf 0x14624c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1da3ac728e3)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e635469893)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd212423809) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2c45682d) (leaf 0x1686c9590)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xcf597242)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21b43282d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x610a212422843084)) (.fork (leaf 0x1622a453889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc05792f0)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ee1dc33857) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x17a2844e88d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xdd5b324a)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d234464889)) (.fork (leaf 0xce18c23827) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc3785f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1762d459893) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e2344668c9)) (.fork (leaf 0x108a0f) (leaf 0x130830))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xba16c0e81b)) (.fork (leaf 0x1d62bc5588b) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xcb58f240)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x10a13f) (leaf 0x87)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19a2744680d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xbc5712e0)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b235c69857)) (.fork (leaf 0xfe1dc39857) (leaf 0x10c611266))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xb215c2a853)) (.fork (leaf 0x15e29c4782f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x17627c4d893) (leaf 0x142854))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12589a)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d21c434867) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2023e4748d9)) (.fork (leaf 0x14e29451883) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1922a444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb355f2bc)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1da394668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xd2d9e33a)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe21bc3582f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x18620c21803)) (.fork (leaf 0x1d22e454889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x16224446889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc3d802fe)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e42c839) (leaf 0x11161b268))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145683504))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe05b924c)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c643b143238dca2c3c3734309911a223c53b43078bf22c0c2fb430394c21af458786ba8603289c5158a7685ff0ff456a83fe85fb056c0b642fb90fe2c8c43e42f78ffa28644ae415382a6299a069c0d30cc229aa176ca610f5e1a4c530855b136e1af2160c2c10576059a175c48b0dc90b9e5328a2f0ec10b960b987230ca6192a16fc37906ea05aa166c78905732244445816c856f0f1425f42b392020aca15ac32b065a059a0a9c15311ae0ace482816c85632b2c3a442af86520c9c0b3415394ce234c0a988d6855b0c6c18b816685573c4c7914217842e354a152c2171aa10a6e10b8d4e8527085c6a64279842e352a0dac1b518cd09de0da8c6484eb06d46314273836a3182138c1b518bd06ee0dd8c5884df06ec62b426d83763152135c1bb18a509a60dd8c508387070c61d4267838630e2132c1c3186d095e0e18c3484ab070c6194253801630aa128c1fd17b509260fe8bd8848f07f45eb424583fa2f5211ec0e5177107960f28ba8847307945d341e783ce2e6a106c1e7173107065c5820d03822df211bc20d16f108c652f880a80ef297403b406594b20192114ca1f0b4e1d22111c32302cd088637986590d8501360268166842f351c0008d48842b1dbc3b887730eea05b445188a514ed07ce4a6894f02d1078e53086c315e21b020e8cbb11766018e2d4806314cd01d62de807514c9070e6178173186106ee6268c4f01cf298c33580e714c906de61e8ab3187d043e6348c6b021e29843458a62836b316c0d08c5c81d3307460d8aab17e502ae0558c068017002c60b8c070366002c0e481fd182e03a45e58bdb17d6002c0fe80e5182e03a460c8bff18022fcc5f38bd9042a2f220d9caa717bd03a66038bc115362f0a005c21701d207f45ee81c9179e07cc5df81e5175e06dc0da81bb038607440d9800b1e423c7c59f400b80162d320d9c1b316b507460e88b648387070c5b941bb83762e0a0dac1b5172506de0f18ba081d307f40e480e503ca079c5f78bf117be2f6c5e58bcd17862eec5d48b9b044207040db8b7b16fa2ddc5b580e916d108865c5860f170d085e0fe81c901ca300c6028bf304262fac5ed8bcd042b2ee45d88a951765084e5f98aa117bd08361068b6702de2da2106c1b716d507f65e8818917a5072607281f3177903960fe820d039207040db8b8d171e2e1c5bd8b7d16ee2dac0728b68841b079c5ce41fd83ca2eaa0f9c1f303ce078c5cf41f383ca2eb20f3cb9500062e5a0f2cba302e22e920f1c1b503922e420dac1bb036a2e020ddc1c303762dc20e1c1d103862d8a0e8c1d103c63c7c78e8b3c83c7002c5a541d183662d620e4c1b503822dfa0dac1bb036a2dba0ddc1c303762d820e1c1c303923c7478d8b3a8393002c5a441c383662d5a0e0c1b5036e2db20dac1bb036a2d7a0ddc1bb03823c6c78c8b388383002c5a341bb83662d520dbc1b516ba06dc0dd8f171e2a2cd20ddc00b168506de0d98b50836b06d40db8f191e2e2cda0dbc00b168906d65a981b394ba2d3a005ca59168100260048aef001506c60048aed001506be0048aeb001506b60048ae90015069e0048ae10015001e0048acf001500160028a87000d06860028a85000d06260028a83000d000e0028a81000d00060008a7f000505ce0008a7d000505c60008a7b000505be0008a79000505b652f8a5b14e505ae52e8a5914e105a652d8a5f14dd059e52c8a5d14d90596529800a82c728fc00541619476002a0afc9d7001505764e9800a82b720840034159903e001a0abc81d000d055640d800682a720640034151902e001a0a7c815000d05364098006829720440034149901e001a0a3c7e7000505163f2800282871f8400141418fba002a09fc67f000d04e633e8006826719ec00341318cf2001a097c677000d04b633a8006825719cc00341298ce2001a093c66f000d049633680068247191c001411d8c86000a08dc6410005046631f8002822f173c00341158b9a001a089c5c9000d04162e380068207171400341018b82001a07fc5bf000d03f62ca800281f7163400140f98b16000a07bc587000d03d62c2800681e7160400340f18afe001a077c57b000d03b62a3800281d7151400140e98a86000a072c5410005038e003853f0009037e003853d00090376003853b0009036600385390009035e0038537000902ee0038535000902e60018533000102de0018531000102d6001852f000102be001852d000102b6001852b0001027e00185290001026e2908008812f147c00440958a3a0022048c4f900110236253800881171294004408989460022043c2b7000902161578004810709e4000408184ea000203fc273000101f6138800080f709bc000406f84ce0022034c2650011017e07d800480b703e4002405981ee001202bc0f300090156077800480a703b4002405181d60012027c0bb0001013605c8000809702dc000404981160012023c08700090116042800480870204002404180fe001201fc07d000900e603d80048067016c000402f80b20002015c057000100a60298004804f00ac000402580520002011c025000100860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x16b646a8a6680ef01d403b45a9800209ea2cfc8d714cd1626001858887f30fe4535459982e602f21a2c34514cd0d2e1a58a66869f0d3c533434d869a299a2cbc1a10d0110062008a6a87ef0fdc53543fd87fa29aa1fdc3fb14d50ffe1ff8a6a827b04f45304137826e298209dc13b14c116560b9864a83eb07d453241f983f229922c9c96114d516464b18a6a8b1f1b04530458d8d8629822c5c6bd14c115fe4b28a6a8a4706c4528426592b629aa123c1710b2d079e0048522836729943b88328812709940498c25183618ac60e40938afe091c60381b3048e301c2bf809303ce2fe45f082450a5e074411c820d0a7a08dc5ba8a8b16ed06ce5f98bf70366079a049c09317bd10ce70484331c1504d609a8a6085af0b4416b816680cb018c0324587993e1bec65042f785ee29aa1e7c3cf02cd152e0b788270ade152a2c2c913123629da2c1c9a1164a266229ec53d1711091e1238c0e86c30d84773458186c23b922bfc247182107460e88bb48a5f14bc5e242cb858e0b2c4e689988afb1b9c53141d383a62ad40eb457b8926120453a45798ffa236a066c0cd00be0752182cdb7060a36e22bbccf10eee33ca2bace09120e382a2b9ccf10efa33ca2b0c70702fa05b42a4c00502d5151e69681c91a55151667f8d0119e233cc6728acd19b9150e6db88931b71150648a8a768a7f1d84532452180020c4429343b194ce0b7c533830f07420d3a1cec2b90a4205b21c6ca17142229da173c9cd09062662129ca6b051e13541fc424f920623fc53b424994d20e741d8839a847b043411a822e842729942dd82e683fb1a3c34a81688393093c3e98a64834b06940d1816683870e344838a6683771a8c3528168836f05bc2a540d38d3e1a640b440d181a2034c53041b5904a26bc42a404f809e020c0b340e5935e251c25440ab86ee0dcc53a400b836e14fc0da81bb03ca312c0e18249047a002c07281c903fa30ac60d8c2d042602ac5ef8c1d0bca2eca055cbb9179a02ac5ef8c1d0c0a2f0a055cbdb17922f645f68bff0156304a11ec23d17ce094c0748bfa8493094c074824917fe30540058c2c8a7f043c63a41b79912321c29f8c77036e31e229fc1e5188e09bc13b8267821e31ca0f2c2670a7e091c60a81e50492300229fcc29048e303c6038c27183a2ab460d424783ca2ff45fd821303cf07045f141e5838208f45f441c1848e14fc2a081e503ce14f40e0454183a22eda29fc52f178d14f65c28573170d001e69c80071a7514ee6b980051ae914e66c088291b0514de72189391c8914d675c89b91d750d861b08ee3143a3b821b0c36114d514ce78181b11e09094678580091e19092611e8bed04a214bc0e48bca847b092429981d1047914ce2978bc88a63359c1548d6483e307c4532452f978201d45e1452d9836307431c863702d914ae6d88dc51b8e36dc6dc8dab15ba368a01bc55f14b200da294c16d031205aa293c29f05a209ea292c5550d8914863fb88548a3f1dcc3b882b88a13000416185088a3b05640b64519948a26d44cd4517938626ac4cf4509850a09ea20fc5a10e910eae1d583a1083e17f2283c9410a0b26c44cf44ff8baa153c2a544fd915e16742cb44fb8c0e17f227cca6b0ff625940a7815910fd13de49d880c89e3039c03a875b03e113a624b84e78ba617540b444df904a13764d7899e89b705340a484b8899b298c374812701ee05b225cca6709662cac46c411594d6258458f89628207040c08a8616896b12c43c5830889672344533412794c610f409386e889631e343c882b8895f0c34185816a83ef298c3e786690879036e53187cf087a0d4433385af02d9014e53284ed01b62994029806d02d5036e53280db03ed12b67048e0b07da247453344ab93fe2cac5034223863e088a0fdc1fb14c912a64cd8b131345129e50e8a6a894b0a9c21244a394c2043423681368937250c4a2816889331afc53044978c32040424ac62502d9124604e8a68891f2a5c0ea448d840203240eb448981c207c2241c82f106205a223fca6b08ce0f341fc4471886e10e40b5446f88c211ac53a44699142229c0b644639432117222fca6711ae2c7c46c41018c32040430a445d91a6299a225c95d14d507de10081f880a707c40fb8053088f080c0b542ff9232247c0b640cb81960bfa21ec6e514c510d6535843901960ff21afc4e506bd0146028816a86c33b8477183611442299a219c911121a05b21ddc7cb077510c626a8346883f168c533441d90562132209c2b9109d102e6528cba881333c41038cf2880f16bc3b343f195f2187a08ec8db14cd03e607c811d02d10d265148348835b3b340d68ece85fb040c17e43ed9c120dec70543e9945228b418443e79bb637c21f2c689139a20941c441a79ca2069c72943e3939a26921dfceed077d0f7e3b58a6487771ebc2eb8a4d0d260d5c3d343938bd217b41c983ba86b30d6477b43bf86b23bd21dec61b07272bdc30e429185220e4a1ddc5e90bda186a1c9c80114d50e4653086bf025a1af21c7c9390ae20d421c5c5d30b2d0e264cf8b3313390d8e74c843b1d350d8677084d71dc50d7e0c584be86bb2134591884a86b7243c53b43599de206bc77943578e661cc40b4432d91660cb21aaca4914a90d4630a8b030c2d0d265168a76867b1cbc396816886771a244d2432d916205a2194ca650ed6) (ReplayFast.packedGroup 6 0x1bb62ad89bf10991bae2db82468d0b24942ad85a70f6e17e226cc7af0d09129e26c84a68dd303d407985fa8757188c2d085fc87530ea431183aa8d2f05a434b81b68dcf29942e485c50cce16bc15c46858d0a1e9a26bc4c509ad04de5308137156204f2372ca67051a0dd41a746e3823e048411144fb8b3a13ec2f446218b5e188c310469b8aa206da34bc69b0d2e05a2370c10902cd01ce03a80730c291b7e3f788030b711b7653189c70df2173236dc87d1102052c26646d987920f1c0b346d580ea1852368c69d139a2662367ca65040601b40fa46cd83420b7a365c5a30c4617f2362ca6b0afe16443fc865d02d905562c8815508951b0e3f985b88d271a4c3d346c1943628020fdca6503f22a740fd44d789ae28021e7c3cd079d1afe53580cf08ee0a3c1298ae307ed1af614185a88d770a8c2d446b7850e16a2353c3dd07b6059a351c4c5097d135e50e84d714d51a5650c894114011a461ec862e85b70b6416d81668d1f25244a581688d1b252431fc8090b7118c670b8e1907da37f46ef8de88c5f13b407084248c5b39d474746139cea3a22149ce651c720a4a308ce0f1c45183e6f28dfe8c1b37946fc460b9b7a374a304cd931b4d14e66c98dac84f309e429c460799ee342a302ccf71a21180e1868ce08bdb332c67045d39996339a138c2711975043e0878c968ac331f464b4547821e324229dcc7d192114de29a8e9d0c623a1a29ac5330c623a2a299c5350a6618bc73345358a6e39da299c533052618b471d45338a62184c71245318a521844708452989ea183c6fd44f589ea18346f344f584d6182c6ea426b8472151c6df4239800e14ec6d4400789ea08e413580071ab913d62988d948473127c11c86091a45127e1e086071a190f061c5860519f10e2e186860319c50c3618685ed19990c3613885d3197909c61348271194d09a608782691925043e12a810f18fd0c2e186889911360c2c29443618e0205d42b042639166166c0b887250b6e0e2a130c26304c100f61e0803c8307127c0c1407989ea01e2033c4f500cd07060e0863e841b0704605820d0a6a308a12ac1c104aa14cc60641ad835a0d8231dc1ad0c7518de31b863a8d173a5475446819d2e3a9a33fce951d4d19f67368e828cf739b474046799c5e0a9233bce071c3919d67028e1c8ce7381c70d46719c0a386a337cddb1be519b66ee8df08cd736cc6e446659b6a3722330cdb51b95193613a8d9e842f345c10b464b9a32085a324ccef1a05191e6768d028c8b33bc68246439986335a320ccc519b1002e0058cb28c7f302c12a41c18c7e07045f2463f97c22fe2128cefb04a109de77c825084df3bec77f42679df23bfa049c093193508de0498c988017024c0058c9c83cb08dc64040938c7e099c13b826f01260794624463f846e321231ec2371905094677e825086b33bbc1ac43619dbe0d8231dcedd06c1160676d85808c733b642c041ad9d6e06b231bceb5035914f6759853c8c6b3ac429e452f9d5e14ba319cead0a5d18c673985378c5e398a152ce4105490a6e71f829a834f38f40d385371c95069e0d38e588c5f18b43178e370a6e391a317c1a71ca918b671086139c1a18466fb860f9bc618366e8860b9b76151e6d2853b8a62364213acd6304e909ce6b0827284db357c13645399ab609aa298c0070a7214ec6ac85311ad114ee29d8d768a7314e46c242179a52085a12bcd2704ad0916692824484f3348411c40078c1209e40038d1f0a8e34ba003c0071a791826684860799ea181666f8603999217b665c85d3994609c66478269821e31ea12acc210419043e29a810f04e209a46208c1f04a9043e0878c6c8a6b3024299cbe117e907465bb81d085572dd40e84251855609442998f0884a3094478842ab855614d42998f068a6b094478741ad835a3b2c29a8ec0835b06b476a453d8a7a3b2429a8ebe8a7b06b4769452f8a5e3b1c29a8ebc8a5f06b476842a5854a14dc72742a5834e397214dc29b0a6e393214dc1a71cb50a4e14985371c910a4e0d38e5684eb09d414985311ae10a4e29d8d7e84eb14e46c6427384e609d42988d6e84eb14ec6be42738a72362a136c26d04e614c46b642738a7635ea136c5391b1109ae135826d0a6235aa136c53b1af109ae29c8d86842f085c13585471a6d09ae0038d4484af0a9412b85471a69095e0038d42848b0a6c12285471a6509160038d4084730a4c11c85471a6108e60038d3e846f08dc13a8093188a09b211bc10f18e10836106827304d6095c621420d821e31ba0e8c2450a5e074411c820d046e14f22a0c94b0cae1c8c2ca44ff83fa120c0b4856d09fd050653187c50c3205043734527846a033c0ea44ad9c12382c25685408a4b000429340bd82e60f2406280bc89fb298437b8524891f05c427e448d82e2174c27e443984020324247848c86ab05bc27f40cb94d610e4065427b80020a141e3827a801300241aa45e982e20e2a110c22114c109660e482588bcb30743158c1a8bc30dac56d836c8bbf0dbc54c83688ba317ec57e86008b9f1f5400489cf126e2952047c189011d17363748a628b971bbc53145c98ed229922e3c76514c917163b38a648b871d8c53245c18dd6298a2dfc6ed14c516f63628a60868f0d1c53345b980021fa228dc95f14d506be0d78a42836306c428d439b873629a22d9c1890ba1))) (q (ReplayFast.packedGroup 6 0x188c24a49658c322bfc30e496381ce10a24b0c5710c31257e06a859892bb0c4415186bc810f021c0b5458b94c2197c4d8858a92b717642fe4349869229924acca6b08ca094a4abca61019e06fe016810b026906e60df81b907f1255615a8347898e203a1a2ca67068a2b7c1a341a1834205b24a4c68f0d8524a6491892914ed251e5338a1f10b524fe4e3888f0f3d212e533884b0b591d8e15588cf103e371c6ec8dc10ec51d6e155875a8a6b233c40f81d10f1a1e4429a4679919e19e2149c81f119e0a4a319c2ab0c6514ce3c8881f119e07443c685331d1d069e46781a68c7b1e4431e42798f1a09e2003c7910f1a07440038dac84db1e3413643c18f2207441e08d1084e71e34139464d8f1a193211bc791046d07963c881e4821f07443c8810e81271e4404944f583a21e343c884f51bf108e63c8878d03a208e2301c79103a2180a1c5c79103a20e2a294c1d10f1a1e44294426b83a21e443c6826b1ba5151e0e887910a8d127e3c881d1093d24f60e887910782342a138c79103a209c2134c79103a209a212ac79103a20952074c79103a203a2186c79103a20c3467346438016190a320c00b0c8118de1558636835b0aac0d6463b855618ea29ec2ab0a7918d615586348cfb207c33e467b903e19ea14dc8cf05350a964678e31054924ee40f8e688fff207c73545239252148a148c7ff0522299a2edc5db0bba07ca498c0e10b3124b60b3822305460d9248dc7ad120d245609a80290275113e22789b90711244e554822e9223175434f81b6921f299c0b489030fe21172486c5d50d3e1a6a090c11f0242059a484c40919fd23ee4d389ad14ed1e4e06c8565092d13f653084fd0aaa1bdc47d478f8f261e3c0b649078f961a743d3459f8b5a2c6c2cf4903915a22bc0b445bd94c216f447dcb0909310c2e6db830b1b710e0e678821119e50df61be838314e923e616182c902cd1b4652686d091eb30743158c1a91e717645ef48f194ce37841f6840691df1a3c0b487f512cd23b634788d102d1238e7528e851d19237e3db858a91b73a644528e9a91b3363c6cb48d786b218e41df88cc91ab0ed4187836491a726bc4d148d194d628643fa844a80171e4464582370015207e72f89511cc11e4661e80d1187d0aae762881e83a307442af82aa8f1b1e343c88a66919f38d44958e32919b3c0412848c5821a2306243845a917b161c63c48b9854e22de2438424916b298c33387010b7d229e53385a5123e12ca452c97712ea05b2451c0750b760da2450ca6b0cba22263f9844a910b0a9c1da836e90f329ac0b686c50ff2056442a4877945e1dd2437ca2f09de0dba435c6250aae1c24432cafb0bf51cd653285af0e692186313862914ed217631185af0c3d216e53387ff0b4e1172425cafd023921260b68567092d211e53189cd0ae2034c36d48438c4616bc30d484190a621542af89b9026917a62da85e8907b29ac3e089af0e1a204241cc7b70ab60c1a3e6ca2d0f9920861da89cd0f05207e4e68a62903b26dc19d481b94c226fc32f830290330a1c40a4817939a15c443e4151909e0544426422194c21a24110464f82d2034c331864e85130a1c53589410cba0a2240ac2a10b510a265358289135e112a409c5bb06a10c8e1918a628b97298c37986670b951da615c876902d9016e02d816a8ec7375c6f78e010ec5204615c816d0ff221523c4c78910a9122e2458880901f138c25f422194c21bcc32c822115ea16f2406c6f302d9202e37a85cc90030d8c75147ed8fda16e23f7c5af06a11fae7468e9e899f33c43c08cf288e711cc26781b0880f37a4106cdfd1c25070653282b90a3e101a074c1c101d208323f4c2e105c604d2385cc9f0e1632823f3c7b704511f964ca898f14011f8e74c89771d350e1e70483871c151d36448874c8c9f07cc327442d88522b6421647858f0a05b23b2c7650b1d1f8613382768fbf327c3838ca08fbb13bc27087748fb7331c66747bb8f7629923ecc0cf039d1f5e26384be8fa715bc0f947ab929a1eaa3e8ccf10f0a33ca17fce0905fe382a3e6c9c900110f7e5318a650cce0f7c099857c8f870474089845c8f8329ac4a087fd135e04c23dfc2a308491eee33381b28f571fc42dc47a585aa0b3c0b347a38332066c0b347a1831a063c0b3479f91022c8444143e5936e0f923cecc9f0e0232823c8cd550522355a3c6cd550ffe355a3c5ca6b128226bc32e82f68eeb28145998a028ec719dc31886791c5619ec14d87628edf1dbc3ba478995ea214a3c1c9390ae222023bfc7f7029a04723beca630de627342be477b8ffa06d23bcc59502d1193e0b4864f0b291dd63ba8a768eef380470b40ef81ee03bc2e5476d81b202ec07784cc8117022c53a476b857205b440388868ed31fe4428476781ce14fa3b2cb0709311d8e33f8e6b0eb61d8673e8e911d45070e0e1816a8eb718dc31a83590c72099c1df82768eaf1dcc0b6474f85aa0b3c0d2474d8e722c843a5c569139a220a3a0c84f1636214239cc569139a220239ac7730b891c9e15c816d0ff206d238bc9330e2d1c7e00081688e2f16ec2b886148dd3155c42786e901ea2bec2ff4131889604c42bf47158ab2213c07b84988e23299433387710b911c3e30f8b010c311c364d787fd01e7213407988548e13155c31285fe8df7188c2d8861a8ddf299c3fe8a2508b9) (q (ReplayFast.packedGroup 6 0x344067844a873f0e7c53e4acd89da1f7419e8a649597091467d8d0e95930c440b34ac78322143c4e84ac5834e39e21b3c36515be0d9a561c8f1034d092e1258abf830a244a55ec0c507f12abe33387010af92a1e53385a7155d095e07080bc848b2a2c122421795161914675821719fe1934689866b04ae0f9c4da86711b5e19e46e2867f1bb22a1c3ad4279951609e255cca8b04ad192e545864a956f2a2c10b4239951608e2135ca8b04d52ace53584d5019e0fdc57183f8955f299c50f845c941b2834430448b890e122a14ac311052a16a2378c9cd01a62692331ca45149221822cac6630b2a04b43784717813a176438b4a27939a289a019c155027e05b2015c02b00660d92021c36f00860d92503c4e109de281a556c22302ce0b6c35d4aab8ab629823b0c9250ab617e2336cd971b6214ac3308dd90cda37b43388e010cf2385c33f8a5d0ec21d6a553c0cf046a1e8402e81ce949702e405a8a630ae21f22523c945148d23366f48e030cee19e433f863706b223341df86390c6a3a8c74889df14ba385c31885751be91f6e67f85450aee1f6a461c38705fe000c23848bf8e56292c5168a048227044c46188bf13112a9626384e10642064425f4aa189aa073a54fc443088a05aa4a9c9b912a625441fc480f94c615a44074713993e1c4c650489b9b6e226c6dc4a9b881233ea4e9c44513a51c5e3e787169533130c0d84a978482274254ac5690dee1732549c00502d9274e22189d2950316dc30a490194ce24045404779815a02d434186550cd21de20ffc20503fe29d2548c7230e4a05a2234cdb708d236e24d0c7bd08922682547ca6d15e21b2a546c55b136e215a545cd1d0482346a049c09319163252544cdcf150637322eec5dd0d351de634787788b23061c1ec8930839b2b140e64297852e16a21e8ca6b0a362c742c842478b3a091a0d2c1a507a21662543cded1d4638047488e1714ba277a4eeca69061e0ed44ee4a8598f215846558c8b0a7529ee53181c90ae217324eeca69057a29ea0baca61019205d409d47c994c6034c21e4693949a1f242eb86929217384c70a85751bea183219dc9cd06750d6e485835a8b1b2984379865b0b19270e0a18a67138628640a689dd08b92a0e1928a6895031fec4254355815e0d5253fc4830a9d29f61d38a7494f70e841cd4a79920616e2536c5a30c4617fa52fc3d707b2257252bc933102529560ea8a9703ad293e16f834c86ab07f41aa49f1894e19f24f2ccf1041e33ca1a6ca67069a2a5c1a749d1954608ba324ca190cf91916324864519e233cc6748cdd159a336a3ffca6b1436112a082c5fb020a17e233eca011632282233dcc0711e603a2014ca6b07fa04ec09a802908e10a96152867c84db0a9433d4245848a09b211bc2371959024e0498cae8cfb1ffc33e42758ffe39fa139c2730f1a09d46d049cb84e636724dac2731b350a6e716829a92bb0284527470387da299c17f87050e0612b23dec9d114c5090612087bd14c123be50c88ee9293126c52b491b802a29522dcc0b70b71243605b894891db23b453548998bae246a40cc2cf062e20623c9c92514d900264e58008866702fc4da407f81ae1e4a03dc07f00f60ccc1b7477f8efe299a3d5c82b0f551e0e1da87828d1b22c4346459f878e0a8c35b42d185a2297a2a9c82d12190b1616283d712b912be2b589e483432264257889b034114962a989f0879b0f3418882870a4911ce2cf8a66875b0eb42394509878e0c7c15185088ac318f42b04a73861e22120a8c9b702a129c63fe89af109929be5358a1902a929b62d38a6c90a7155c4294a6d8ffa289446e4a5f87ae205252ece2b0535296e2b8843c94b3028c3534a5782d2034c3348719148d2956353881494a722ac50f8a518e3a21da527c0a302cd291e32b8594921b15ac48649118ad62442521ca63102e2024423480f8dee17021e9c19d101d0f461e883d302cd288e5118a6a94831ff437646798cf219ea51fc271191524ee70981a79276389c0d3496d92da3a6a464c5fd15e217fa406c6f710191e9e3e487a6918f231c464844a91c7238c31a48939b6e224c6dc45b989361fd42dc4a3d9b6e2b746dc46118c220a4a51dc571110128e641289b9134528ce530813d151a04ea2e3c5c5161a171a518c1070216059a513c0d31331288e32f89b1089501160e7804503a928865328cdb0aee28766728cfa91bf29842ad88de9423028416d47618ffe1d82004c7d50011111e100844693ff0c643c3c4c9097d16fe53186f30cce16fa2b9ccf119e615cc3c38a768a8b34042a28cdb19c903be427815101de05b2343c3d70d75153e2b786870a9e06da4f9c4cf0fa205b24f8c6870a95279634383548f1f2994276848882f733c43c78cf282ef05dc0bd8a7493c3385c7518e2b1d220a6c4efc7ff1cf927762d1816c84cb034413249db8b3a1fd40b440518276245402849d9851a05aa4ebc7c90a7d273e4e78a6a93ab0dfc53a49d3914a000c0b549cf8a362c242bf49c980060e040b549c7923205b2094c1290b81270e53387f5143204724e0c9b7134926f64d78878911329ac0b4868f111126ee517893114c926d606a81090b3126b62a18dc093132154079898893571ff44d788550e1a26260ab816c9017298c3e2880a930324944958a67061e0e6a4bbcc9f194205d40be816a892b) (ReplayFast.packedGroup 6 0x22d20a7c14f0ca122d609d81298e021c1c0b64123826604a207dc0fb0246292a44bc02d14d60f8c53148878186164240fc2410f5e2c3a40ec0df01ba125430f8af91085083e678820f19e51f8624a807f0aca1856580861e81f724cc53185710c2a03ec3c6c4830f191f1e073879781861662016c02d14d10e763a0855707391e464c689931401025e06780968f1b298c2b889330202290a3b8c0a301421144556475b8aa6243a38dc925121d00b605180a108a200b40c68aac805b112422880cf012e00b405180a10e36115c22987bd047a072453185710ee222bc45687c901ce1d6a3b8ca630ae2114422b8771017a24c40738a6505d626544c7867c8ee3028c05084511559045e08b83288ec700044ae475b817a2ab2399c8c90bfe157c09a471b8e3629a2398c7230e4a243a38dc45108a62a92119c233048608ba370c939008519464418af9110d18e62b6869a8b9b1c6c2f441d18c220744279c3ed1bbd0c263b987710ede225c0b640fd86b20efc3f040a98c720efa016c5e30059025e2538a1907f100b601687ad0e422c62016ca4d01fa00b43d7890714c500b61138a4d005a22b445781bb01fa08d40678a690dc2112422b81350abe245409d88ab16562a0c228845508a61ef405484d1098e132c53189070f621ea41848a6305e20e6c04b80a70f9615c40bc85cc861313cc3e388b5061225044c6897900521d040c482b889e708d4228844908ae2994279894109da075a279ca6514c6115c2248a4d046a114425584f307c6075a054c55f124a0fe420180cd008a073c4a087fd135e2b9c0b580630152259c4d280050bfe2b5c328849486132934228844908ae12ac5148a2d140e20941f1830907fa00a4410840f00851b862248457011a04ec53187af120d1ae62d4802b02cd03f601688ad06ae22bc0dd8b2b13f21cc44f789fd01fa15b434d466d8dc22b82320ca890c8219b2298c64111990a4e37088f3147d074654488f30dc22a2c149878d03a21e442988e22842f2a2432082168a6f2a2432087628a6b19043ad452f8dc223cc5448a8b0a690aae54486e111e62a2c1558791103e233c3c681d10a6e14ba299ca890dc223cc54585328c172a2430540078dc223cc5458006878323cc37083c08cdf2a2433743e795120f9a087c8f3021d13d654488f30dc22a2c27a460391e61b84301438b91e61b841c5452995121b844798a8b0a51151e4798546893f23cc370849e8c8723cc370893c84e323cc370827084d323cc13440e991e603a2205c6e108150c3637088f3061917e6370864280171b840058cc319b10d663208358877f19041df454b9512375a25ec6e119810e7e3708cbe832f2a246ec40a794d20e7c53a83af073500b653480cf0892115c05382410f5e04d43d487b1149a1144492855f005a033c224845704821ebc09a855f0e661e5c0cb81f30a96298a0cbc0cf08a21124399873115ae2c6c1fc84a704d61cac532819308ae293450484f303ad00b62fc8197094e131c3f28a0514021a544c6897907fa298c20684bd0a9621dc51488bf03e60c240b8848f10421d040c68075005a24b20cbc451089211541fc81970ffa26bc016835c8bf3033c224845704821ebc09a855f124a245409d8a4d08a21ef42fc8941131a25e44c78a6304d60ff41fc840d005210442538189017a28142a581f302e2123c0eb8aad0f8e1d6401688b501dd12f60c28a64832f0fe42018695097a065c0ca8167081e16a22fccb150806011423841d787fa1ae401440a7819e114422484570f7a2c640c987310e561ccc5328ad716360ff4531869d014e07cc2a8854a814f298c56b8925149a033c40e8235026a2454053806303ae080c23840a78abe029c2fc4b1b949a1ef44a089af134a1a745314b19949a241c5314b15894e131c50046b988221b3a01ac0350d7204d21f1c69d135e29344a0882507c52c4e492855f0bf11bbe49286ee8c370fc430d44b585721e7a166c4b5059a0c223abc7710ead0316062859884d7033c26383f8812324cc40b408b87fa022c1fc809107f908e63708a8911e608e43058ab504d5235e320863b11ad2c462048cda961f29840648a3300b2075254fca9f03122292584c09914d12c1e068851b165e0992582ccfd198e17b257fc6570ffd2bf62b881010db52bde5318571139a1732302c60504892bd6073843c95e326e44cd4aef94c2031423b813495db1a9c25f4183935e25044cd418183060602575c0e7017903561518368817f035405f859895d3033c5504ab5947a368a320cee909de3baa300c6e1198219022a2cceb0a8908462fe8af30c0101ae03a806b0c3d083e108820f02d524263508a628dc332d40c98cb68abb299466e8ce9121113ae2008ab507f9079e27581e689cb13943eb444793be3a42088c1110dc10eb621c844683f7181c13c40358aba00d4530405f84760eb202ac05500be07ea572c60d0c21111e223816b00c2075a571c23502692a761b68a9d06dd2b8647988f5147d28766638409199e287256fc8f3180e23d413440fd93262b5c07e8a0884ab23cc12a4add99a2339454d4adb936a36ba56cca67124a169c2594ad7905620b40b44ad582ce01c41b247d78796142c19087d695a729ac4d7857e84ab23d412a4ad194d6135423380cf154e0f3c1ff49db94ce212c4ed845e959f29a4554839a94fb)))) (q (q (ReplayFast.packedGroup 6 0x176449284170832298c3e782ef061e242c425815b02da155c03f886310ad0bbe4d7836f05e228643fe83351096242c177898885e30bd41cd404f829e013c187890b05721bbc0b6404f94321f04492836506de01d40278a19066a242c177883c809f0fc41cd81c9009e244a0a7c159029d0bbe17882ef02692c861ee83db12b92c6e5548a6895ab154c563c94d067a23340f949f193e22c6a21ac1f301a6160a206c40d159a129c1fd426b94c229ac06783fd122a09ac21a840f010d2a265308477037d268e4698a8913452a566898ab893fb06343d082230d750be63aa875f0ee900ae53082f900551406051822313f90fc6424849507e10e9e28083a715290fde654839e85f30c840c280a101461a9c40a89fc811729845358477019e0ff4208840f07f2134421a89570a121e8413582351226245451983f70136021c03783af011500ae28783210322299453082350f7a244c04d80a101461a9c563819114c208d4489809b05f200aa563c9fd018602245568ac7093927f6050895d11f21aea48dc10704ad19261118ad487ef142411182c18f421e5a157c951080a19f425383f684d7105c20684ea84b72504324407985820aba03bca6b078a09aa015c19109c20a9c53082350642143c15e891313fa0d9402181ed0056028c03b82af00f2030c12d8aac902b030c4984729854e088c40a8ad486c30d8465042af855e246c0b343859b82152a1bfce091c1627bc1c2837f02ed0e76492839c8a6b1ca4466430b9bea0c2c4678dc50ce2065c33c8ded0cfe380429a4b1f881633424a9c95313392c6e46989a313720fe248ec1850a4d207620585ec8b0316bc40e43bf8b020efa422c92508e6117448e884510c217fa02ac055010d2c661878ace961f01d430f4af595ea07d21a0c4d5067207620efc1dd03be0d92046c0d113ba0d041a1870d039e05b43a386ca81130224046813a917f286445f4b058ffa2b4a580ca7d02692be6000833c828729840678137027628cc4dc899f124a157c069814310992b9e107800513e5062664f8ca112ee06240944aad93a208bc519806f04b1085e63c81e5012612f412a8a85073e33542a28d13157226d46d786010c8a2adc326866b07ce37d453082170a6e0e1c1c08dab12ee365c1868aca93c33344556453593c214d2563c2610941255e530823512ad06fe0df8a60955b336c5108ce516092a7e6878244810f0dbc021808695332fcc60388f50c05235e52e867f13be3a44751863511ad132e0c284cb040a149a14fc29f0b512a5611f8a98893f127c13c4a89937209aa1cec2b907392a062ab884e93fb08d4563498d94c229ac067802892171ff450c87c28f1b3a6454f8e9a8d5b1bcc32d858e8a9f2a5453144f39bd637f448584f31c2512c63fe89af0a9d0b3625882cc8d5329ac3fe89af144a112a305ca630f1a15c44998a8084d709ac535454f8cba259a22bc6090c15114e482847288a3025c535402d8bb200b2224c33d0bd100b64928a69005a2984228844908ae114c4a0898d14c629ac27584110a9e07cc0b886a9031a028c55646a9951a2a22229c453031a063c22880a31559114e0168a6114c61a244fe87af0482114422b84530f7a08bc04c81c90142028c547857115ee0c8c35486ad101a039c5378aad151b031c2cc4a8981462ab24feca69005a2984531868915ce264c4be809913fa2a3c54482b902da1fdc5464a0f941e1dd23f6c8030fd92b9e534802d14c2298c34487bd013214944e087610b3a07ca570c357120d17462aa86250ba1270641289c08d271cac3494a8b82de13fa544ca610ab626dc1c84a7f94c21a244d8858c89d713ac5354a47813e29fa51fc4950ba1282e3fe84b293fb298437b8555093100b60168a688c7f322c31f8a6293f324e453180d30ae21f3c1c781f70b5e120c4234979902e052c24b4897828a205a3e3c6990cd2291a3b8c1290af91bbe2ab88568dc324e41dc88488c7f151c4bc456f8ade06da22ac7f50c7d108e29e88d685d7169c377402f924a1ff4426402d94c600b45358897005e028c5418a1908a2115c22987bd0ae20bac5318a83149a089c34e87cb0d2a115415742eb86421f943b8818d0f2e08f407381c905d500be2288423005e028c0c68aac8847225c0168a6b14c6250450c842313f227f222ac7c70879108e22a845108461aec502442389de00b4535845708aa11442ec848714c628644a084490f7a282c51787cf0d76027405080a3046a059c06187970ae2039c211885d05d615f4191897f027604a41b086e109f1282e53289fd09de00b4535845308ae11542288a631432121423e8897132e25fc34e869f0d3208cc48187e5097e27fc26184c1124a1ff43e089db08ba029c0894a0581461e824fec45308ae114453187bd0ae2028405189fd0146028453185710f9610f40738797155927f611e81c9087a039c3cb8aac93f3265434f86991206282a07ec1ad0b0203f24f7c38702d60e0670483811c1527264d78825134906560ca879692f3102c45e8292927b249415c877a9093210c42448f381b22122467ce091c160e1c4e482fe919b16742f448bf8ffa117245ac7fb0929225e0168a6b0bb2114444b809d0142028c556817314c615c44a0819308a2112422b84530f7a08f411a80c3039224c42cc8a6501ce1cbc42e87c90afa0c8c24188ad0dbe) (q (ReplayFast.packedGroup 6 0x41c6458c95013620941c4844f136626a404b89af00ee2acc2758e850a2a29245358e711dae377c2088437013a387c36789770cf632a429d839f081633542ae8add1a26343c55c824504e6272c1b18a631bea3aac2808d8f0c82230c25687c50dfa2bda04bc7bd0112022c0158a6514c229a4083810b0136209422783890446298c0c28583128229ac55984eb012e103c2088a6509da25344a789a9136602642a9821d12ba07cc0f886bb09ce167403a8397091e2a744f685cf1089026e08587bd104a0e244d78a6b01421b62045ca61005602245348a65030a08d427687bd0116254405080a30db2137c535408b902a028c4ae822305461aec41483970712010c4dc89af131902260158a65030a298411a84ed121229a412589130392026c1218a630d3e1a640458515166626444bd80a1014624942ec80891a0e31e40f28093097a2994530823514d2092c33d8a85073e33542ae8d131572337404c8bf3180e23d41498add1a1e09144e585d9124a028c0508e1f081218043238ab704e606144898a63039213b43de8eab0832106c2028b210db23a647428ed714d639bc17b87fd14322b4c3e080ed01a2072427683b502260c3c5398339066e077c0ec40ed9b46053c2a185710cd636bc24a84971b8a187c49c819700ea19bc0fa83670402377c4ed890b061626aa044c8150a022574111800105461aec06983970b3a24b454e81df00ea15c4247861f13c62a44311883d019e0d042658527011211cc26889d4811700ac5328d0714c2242411a8a69049619ec542839f030a244c1218c8b0136301c0458a61046a29ac067808914ca061412b83631ce213b42048c791d562aa404c80a1014625745f986d904460a8c28488f50236255435d8d8f0526224c76b83970f4a334470f80ed1b46377c742821681171ef44a0882511a500ae01587bd011629342c185db01e5022e0158a610d4a1ef4526808d14d6033c08b8825158e022a08dca6b019e11d426883f8822f29ac3de8951078a28e415740f3904a18e456340eb93c2102467d408d949a1ef44a0882511a5022e4d189f0805729843de802b020e298c534895d0aa61f3c000833d119a05a4027c669149500ae0278b1b14c208d46838df518f2079404984bd0c023aac0158a6b1ce20d8c534808b013a02645528d8f180e19ec5f98ed7150a23d41cf829319aa33443228545156e344c3268ab9136a02346d185431b5e387c3358dc5032e19bc0798b1b009e00ac5358a69013202740468e1f0a86368c33d8a85073e2fcc63c8a61180e23d41498cd1154a3b5c0458d8f046a341c7558c8b022e26e40e487bd01d5045e53583631ce229845598e85131a377c1c1821681e7244c0c289e11a1e09146cb8dab1d0a14da075c825071229a42ec809d14c208d4531855315aa15c4079885d016e1eac1ce8aaf028502360278a69014602845308235022e2c6c027802b14d629840678a6914c6028c15383b50aa603ac534882b10520cf4206808c81d7022c73882351a0e086c07589b907fa09ac2088797044503ae10d8e1f14d2026404e8a6315aa154c2498d8f18f2079404984bd0cf62a141cf8cd517e6298460388f5052633442a28d13157226d43008645156e19344928aa51dae033c1b182351bea1ef4755838901e602dc00087f10f562574075884d028602fc40a8ddf0abe278409a8d0f1d0a11d4122837f0c8103ce19e88cd01a500ae0278b1b14c208d43de8a6901462504015811b00562c6c0278a691432028c05089af14c208d43de82a7076a298c2a980f3105620a419e8acd011903ce1c4811714c6124c5308235135e1ff450c894114fa0224492809d043603ac45f890b150e018c2ce81cf03a6034c1f781e100d21b0c48a813b04b21dfc02c80f28237137c08d882514c208d44d787fd1432250453e80890bb2249404e87bd0392026c10d8a63093a15c4250885d04c2056c5308aad04ae14020adc84d10aa0e742af888b0cce1dc409b411b9226064c3d088cd0002034c531411782b6244a079c12903020972075c21b076a124c1538a61046a02244ee8819109a25742af8797026e04d4210806f08ea03b2046c8cd15ae05cc11186b8805700ac58d804f14d22504492809d01461ff44d78a61046a1ef417b80eb1636013c5348a190f8225043fe8ad3135e0bdc53080990bb2249405180a1013a08d43de8a630aa61f3c41283890d32044c0ad83b51432277418780f310aa0564046816d073616bc2d1885d0f4a237436b8815022d03ae41284df023603ac3de89410ffa28645698825029e1f045308235135e29f404485d9124a072404d821b07e212742d782f9094220f41308aac81d7244c0c9818d0f4223342808001109a03ac0b4415b831a1e944fe4113943224943fe88bf1216212c2ce815b02d205b4361887500fd00ae58d804f14d2286449287fd135e13840c889ff154a0c8401588bf10961f042ce811315ae20a40b986bb12b9013e58d8a69009e29ac1e383c912b90bbe333857c81db0c3c055836e809f26bc53087fd12a208d450c8a7d0f7a20944cf809d0142028c36c85d905ee1f04569811b009e24e41da814f0dc212540e48965122603b40c987a1119a1c7a027ca190ffa254405080a30db22b4c3e085d9124a02744d7841708321ef4027809d12a226bc05080a30db228643fe8ad30f82) (ReplayFast.packedGroup 6 0x1edc2c548518292052c42848d394220284051895d079e1ada281c65311bd06c628181b091270f0c28882d3112512d64e684b48e4f0ae44128a810e4d20b657988508bbb20b40dd85dc91871e8411e434b80c20de41a548bf94d6197c50d815484f70a8413d48b9949a241a0a6c14d02ae21fa454c185046a10e2451c9af095109ae1fb858704d50a5e2858a6884fb09f414b425d84ba2a7a44ec1f3136e0cea439ce15034d11fe12087af00ba044448a436b8cbe1ffa10aca6b08ce2af4535404994d6033c23f404790e6227410a4039808e00e41b5403f809200fc1b547db999e157467587da882b2c145354087882a021a12ec2550c7a32541fb8cd1061a09741224109924a0422429c89110a5050e1c5814287df33741f744579b1e115a44fc97714c2161c531489b94c2090406781348817034417641af871a06ba122c2550c7a32541fb853b081603ac663838b048a2c44302489588da2312449c4671189181e56b840f02d116f629e87d90c0e3a822acc5590b79221e088846d08b521ce3b7889f042917de492855b0bed1a3e50c868e89b31f2c26c48458ab61262347c68f1401209e1ab8a008dfb0c7c37e458f8ede1722092c1250b1d20664928a4087530ea449c839a902b14f47098ac50fb11fae492855b06b91f8653589bf0caa252c17b467794d611064d88941089510fe220843f14e90f066cb852b1b6212b43308e01032e19dc1e047d99d0a0d8c3f541af835e29da3e3c96d1d311ee629a8168827f04ac09f85c28f57138445c479f8ab626dc56b884c8eff33ec25047798ee6107a31cc9b50c7117ee2ab86250bf51ca612a87288ed716ec2e2475b96522b6239ccdc5032d1cc65f98c07153223d427a41d9904a076227ac1fb0aee16e20e8c4f503a1180e2dc86030aee07ea377ca6108ce1bba394c56107ed1bbe53082350ddd1c7e4a989988e3317641f846ff8ffa213237ec2cf053d115e6d1854308ad1bbe067813a8daf1f44361c38306c10c2644a830889371ff449289af133e21342a8849a89bb039c3b8439d904a0e72228c8090121097e56b84dc84b32864228403d84b200dc01e825e8d5b119c06784d50805083e4f98003041d1a4e4928a8684df09bc12840f794c61ce42b480f68c9f0ae4327467b831627fa0a1c605028609122d2c2a911ce0dba229c5a508a50dfe06b837e8537384c14d466f939636ba336ce150535193e2b488828c9b0ae43b585690f3d001666d8a65198e322c5f9800514c504262d1890511b902360848886800b02342f6800486db01d41b640f781ee1702325c10d15460cd2133c26704ed190e4ae8a688b3f167422e452d94422a7a059c6fd0dfe29da002c1fb099e0e0c2cf8c1d183614b40598005041d106e4a1841a8c8303a429d46399b5e18566e284ac86570cac4ae46099cf63a347528635035a099c30a82768b07298c417848310e6160a130c38504c2226c304817b03f518ce2b887cf14ad18561df86331d3e3a841b186079cde184a300cd8f0b99177e48c818881d7331c66785d301d5176e7018e1682f3327c0bc8ca08b9b14e42a183848b73331c1c581fb16220fba2cfcc7914c207ec1f787d106c30d8464f4475820e11d22c1c6690f91152e74c89d31d3506560ca895c834b005c00981a4889302dc04f8448801b00540068aa68a9302bc05c8a788a6f1ebc3494523930229a2279c8270baa18e2275c0b90e5a1de2139c64b04e5139655b827289a3192c32644cb956e1932137c35904dd099e1ac8266832f065c33744bd832e37ba256c1971bd908de11b84bc8127024c25e44a19a2a2ae21cfccab073d12765268ae0892705144e1447b962e1cc223cca910c9d11d60c3881488ab22fc533444f8d5a298221bc90b14cd106e4548454883302b4523403588f600d220bc18b09c9025e1e2809686ab027c1aa437186f213b418783b500da0a9c1b8440f815e16e2206c0af12190e9e23c83a6880f1c643e344058b361732175c2eb14cd0a565838a6a84ff09fc14a4401937226821ecc3c710310cce1ec833287fb22b43d543118622167a12ec25d13c10bc627988f084f30bc413c43fb94ca16ec4eb43ef8c8609e2047c061011d0f0633c8e1711ad097612e8adc86ff03643f04245878209121a0c235157d0cde12788fc866b08d40c8822e8617125430a849685f3131c3ec42f58816174a178c6030812181a157ca45142a282207ec6350c6603f2106c20d053509ae542839e84c3370c2a5425d828633ea118c4ed054e0ed439482cf0c910876563867c84370aa4118421793ba377a105c04f0eb5082652289b30f72148a100c5b513f1013e53187cf009d07c63e7838e83bf177c1b788a312720d420ecc94111a5075e535840115620fea0c0c5150a1e287c500415b90c208420a1c57719b9026e04d8278826f04dc09e80d10895046e5f98c79180e23d41494117880e069a089ca9b14c9042e6788cf302f6082c104854881e709d474840ed813a29a204dc81d0c0d02365f98c790cd902262b3896480ef26b42a5402b805608ac03b402b805629940c28077011a29ac530802b14ca033c3de8a4d0112160c4a884ed046a075c4dc88251339025e2878aa4811301dc044408b9b560e12044c69d14c501de0158a65081231e40f280930c02337432384ed097a29843de8d07030a2adc0448a690116))) (q (q (ReplayFast.packedGroup 6 0x298c34e80ea837306e42178a628373026411681bb01420064414822b044e178c3cd87af14c2033c0c1895d05b6000403e840b03721c7c4e68a628377028400c88290456089c2f182190306257416d8001081606e41ab81cf00c60ec43b0828103762bc2116c0d1019e0bb20dcc4a7098e091a0c1c9bb151a04cc12c41438ad6298a04fc5dd013e22bc2478ac7023701d4532878f122d032e47c82e302662bbc29b8a6480c329a40308a63013224941138019072e0e64414822b0bc6086434e842f0aa609c426a80630672032c04c822b044e1e64395830714ca154420040cb8bc21364483807514c21234067852703e6016c2fe82cb095217bc37f844d019501861138a690456178c531869d085e154c03080eb8f4e127453281330ec5018610c822714d20264138806100320e541cc84d50dca227c663822d07763b5c6fa8bf304aa027447a8c070c7a043c1358e1f04561e6c3d781b914c231e408d8d8f0a4e033c075805b02860b64508844d08fe03040b5414384aa18f4087826b012633543ed84a1136a002c32284d106c63a144148eab0306267473883c102862734646440182661d8c1ab43bb898a0ada062c46511810306060895e803308ac1138a6908160064395835714ca0004099895c8033006434e8a628033102c20080b714d20064533822b044e0c444ae80c514c20eec53140c5818a298c07387cb0ac5102e35284f28803177453480a101462094526801914ce08ac1138a630f961a7426c86d10ae20c4453088f111390fee13183b100c609c21d8c8b30dd50a064a781f3065a1baa138c4d515d2102c0e741b994ce0a3c26a87af04e2298423b80cf122a0ec202dc06109aa26e44db89af00b60a340dc40cb95d213540678061122a032a12cc0e714ca1cac1fd421d876a148a032ca67061e1b92029c465005a116a00cc019012e29a200cca690032298429b8a6514c608ac113813312ba00042a983ba8033298c52680190e56209c49280cf0456178c10c88b90f521ec4029882b129a1fc439983e90955014e2a9801900a605cc48187b880a72c245348019104e154c52680a1014608b411582270bc608644ae805308ce019445789cd086901965268535139a10d2029c72b1172293429b80cf0bae245401b803b00ce014c0678537122a04ec2178281050e01942178a4d019e0114253821d120622bc4b6845b0f7a013a032c16b00ca01640e9405384b2087454186ba8033209c6c78b09019e29345f982550c7a29a404e8c0711ea043c13580a31c3e08ac113821f0432299466e8a630d3a10bc2a98cc7143a102412b895d044600041dd8357023617b430280191206253c53282a30d760a04029891507c21004215401984aa18f4087826b012633542ae8cdd14ca287425089b51b2e14ac005864509a236c4330819718f2102466380cf149a3b5c34a8e711d0a0d8c18880190d76377c14084ad00a6227c48a84671d56322c298849f0b9925b600089cd08691d865898761026925562a88a70904f29a405080a30456089c4b6850902ce2552123c8ab149a0d5c41381f30b6e091a4b6c69d14c525564aa87cb14c5255606280e714c6158e2b885628bfb08ac2f1895b0bfa1e6c233899a8e93169c4ad4133818e24c2096c12d02661d224a9c9bd14d5186658e884e815711f405540f58202186407a816c929706ec4cd4943956a0e1248bc4ed12590f065338de107da0f023e1c7c3023a245c0b6429f850a0a7a15bc4e1056d192e286864a820715c4081403980720192486c90d14d11a8e18c86a2921b02640528684921717dc04c8a688bef1a143db85a7160617da40dca610ab6206a3d3c72b0f4d1d9653189cd0a9d10ce5308689101a1d920e1c4330006070a14ec29d06ea0da2478c0e70ac51a3e1898a0083af22b434740cb8196075a44ec167079e03122b1ca63139a10f21b5c2a905f507e60e487cf03f107d603a85bb03e906de2b181b6811f0dac535406d80da023a20dc82f0835075e535816b08e2075a44dc7f710ad17764a681f30ada1772438c4ed0c91215636c8a8c89f722bc27d482d905a2152420c2a70c5d0066532801f00320614029481f88121f445324697898e0644293456b82d215ac34b4237846e327c04981e518f231dc5608ca08f1313bc51a4245904a22720a1c14304891cce3c48840868f062c1a3472187aa23c2138c7ad103d0976138825c8e2b1c54530464f81ae193a2c1c8710b0512c651284b0885f1c8421745038172140a2eec09f0bb90d2e1a58a668baf1ebc44d44d98bae1362229c45314cd1a4e3498a66834b003c0d245c78b8e299213dc2bb04f5082650b82088387070c704426b84d6298a282c01b0032227a00ec021003a227a1a6c6890a090a2e533828b06ea0d322fec5fd04821cca1ffc2df1539016e1ff805b0275241616782d50f460b3c3d28a3104ad118e4db8689071101364a088a2804f020c013804c83cf079c055428385220a0c2318a669193188c464461d9426283207fc62301fe187244cc9cd138110be5268898809329ac26a8a6b050e0122211ce9f1dae108a215c42f157610aa281ca6103fa26dc28148fd912216220ebc28d03ad073606784d5039a2ba2356c3c302d611c414686ac91e30a5c271867a8387382c1c381c291bb201c17d48d7892a05b42d8861c80b7245402d458b94c2) (ReplayFast.packedGroup 6 0x2ad46d5403b94c208d401d45518aa2178a2cfca67115e167a1f0c2a7090e0f0c2158a69108218841f086fd12b9188631e82a7090e0f0c3108a690a22116c371884111a518f65338487078629a44498a611082257428486fd052226dc3f5462185a629a230ecb1f117a14c230cca0512250db630f870f06d9095612a839f19160bb2302c2f5159615842f7c4090bdd17fe0d381c31c250a6660388f50a8d006e1da801b053205722fec829159d0e961d2892b107116b61eb82a1116d10ae243842a8733299c51285ac833f067c1cc45f98a761572251c4e30316128a2f9c7b710350c2618487568bdf336c40e45ed94ca337420485e999ca1dfa2f1c71b14cd03a60748c95073e099463c86408ba7174c53345dd94c231dc2c387288baf14c458f8c790b0e298a2e9c7fd144a1d6c17541158bf20452272c5350a7619142ae84e4821f03a408744ad9b8e12b225ecdc70979065e6e381968b27371425e433993960ce22b6c9cb1b6115ae4da83388ac726d46d844a199fa12822b0ccfd153d08de11b8cd28a9b08dc66a400b846e002a049c09319a514ee0498cd48a6b024c00542938526174a299c2930bd914c61498cd084ab09542b044b384aa18f20b7c0dd0a61005600a816e87ff28c41ff43bb8f86299a1d8c01310a90d76232835c86fb12cc53342bb8d060ec214fc2d306f9061e1dd8a628267061c09941d785760a7a05bc0b703ad0ee61dc838e868f0f141a345038176193a23fc8af08fd02c60e480750162187a05ac0b50a0514c640686590d8d060648181808a5f145453441158c8a0452295c0d10ffd149e41286d086071cec39b830289cb2a542724115822a139228dc9cd09bd0d564188354837306e453140e981d218f21aac56d06a9112e5328cdb0aee08b21f7c1c90681046608c809e82df1a9c35d411987de05cc534850f02de27ec59588af115a2a0c531851b0ae228444ae80d3139a1a1c0fb829114ca067404b823d14d6072401c8119135e112a28dca6313f627d445788ad104a289a1f7ca630aa6240a0b7ca6114d205bc04b87e082df22bc4568a61120605bc27f438b87160fba088c4670222116a1f7c4f507dd0d764dc846715560d7226cc53309a714bc75044cf82222272145ca67061e0a2a259ca2514151296259892b0735116627084a4856f0c8415b41058ab60412226cc9f194214143c6870714c501b6101837900d900be4c5897d13260b1c22c844d14321ff440c802f14c2157c53e8ae2895708ac4b344a789de138450144a38992127e14b83d5097d127614882870691123e1a48ad6842729943e78669042512265308235094511fe39788cc88632494429423f937e1da202eca6700ba10c20d8c4d3047e0e8c0d84451858e142c22d4435906e20fc440442992722b3a20ec3d50a1a0fea0dbc54d036d102e07383d50f55100616c831087ff1e8c12b816687f7064406543c790ca17fa1e0c6270f661d221ddc54f161a203a1d9c2670a2609ba1d8c66905c9081e3c0820714c9032e18980ca83c729844d881e286fb20a4451417f82fe0df21ccca6509c612221b7c94d06dd0e56241845086df07cc4a78a8a86d328bc3b543319452283a141c285050629aa132ca631916161c13241158fb62a52019c033022907564d787f30839032623e848514e9015e53080c900ae0752197c63f0bd9073e198832f039d0d5e53589250ffa1b2c2fd813102d90d2657f8a6a867319843328ab51b5d0bb612a853a8597298c2b887cf0c421b6a138c4cf0fa209ae15c8a811021044e0898a9e8357214c44885570c3106a60d481ab0269099664a83f680b7016c53541df8ea21d4c21e40c187920302039c36f06d2077c49c807314c9090e121824d14e90986215842901ce1ef401c41518ab60542062c2bf0189096666e827883a714e40e942478dee1622116cce919fd08ae4b5897114ed087e4db884484331f143ea8a768117368c2a1808a83a7250c130405980b229aa0ddca4d003229ac4a08a630d3a27344e441b9939a00e20c1c3b306e62a720aec30f07fd050e05d814282b31874098414381ae23ca08dc2d3043903ae5358a190829032e270878680b303441328b310b25015e02b80590275027e00c8a6b07c6298a041c159105901f653589450232146a033c7f910590146022805080c3166c56b405b8afe2c2c2c940418cbe1b1a00cc019078e0f244ae8a688077033c48a4025810600940b3403994b6298a01bc5a1042100a64df865f11bd00665268a690052006435284f28033006406880cf05d900660dc8a6701420064414822b044e178c10c8037085e298a01bc27103061354031895d05b60754000805b06ae0fec140894a805329a404c8019072e0e640508025105208ac113821f0bc608640308a6701d61e643d787ad14c2033c04b80cb023626e44d78915026a157c01b803b00ce027c25584ef0072074c0e78b15115e22b40148173028500a61cb80a1004a08ac10c895d125a01f402080288237026411387af14c2033c3d887a90f321e6c4928019072e02840128829043e178c0ae85510bde17cc2fe894f03e6240c24785e90235057610c82270456006405080990196025c4928397004a20a410f85e3109a1d040ae859d1176232c2ee8a0082bb17fc314809f0956266c4d28a1102ba04cc1a440eb94d2178c113822b0816)) (q (ReplayFast.packedGroup 6 0x322c534809d180e23d42a38d0714c6161c30287131bd2028c05084b3012604543ed8a950d020f9c2ec8a6b14ce27343448281072201243d084cf0a4a230a028ca6108ce033c024810d046a0fe43d084cf051a01422e0ceab07ca298463c855999162fcc1768a6b14c6341c6f08cc704ca333c5348e1f013a301c47a8293019a1c4c6f480971bc22fcc2598cc7012609943ed8d07152a18e408a868107ce39c45358a670ab2027447a85d914c62fcc17d879d0b8115666fa83ed05561ddc13686bc86371c5c18d8a64819b15642ae402394d613545308467019e01240868235001a00ec09a8023079e2b443d083f9019a01144ec40ff81fe23222e0cde10966331c04982650fb6341c54a8639199e322c04e8c070a8e18143898de90716115c30782c10a86363c08a868107ce39c45338da314c61c5c5328cdd081214a433687ab07da19cc136452581ce072401c4391936e298c34489cd1bc2331c5f98265199e322c60388f50a8e341c2c386050e2637a42ad85710966024c3ed8a951b46363c56d81150d020f9c533812505360bee41289cd0ae224cc17d874d100e235a092ca630de604942e04281936e298c3448825139a1c4c2ad85d90a4a29a404e85711c3e368c6c78adb1ce229ac1938245129e3a141b183150e2e182c140893305f61d342db8a6503920e4c40388d7030a08f41c8431b86320d1a02eca6706360172289ce1f0c890a6e6cb84bd1bea37f41f6829b1ce218841368a6b06c60e7c20e85131d0a111c75181a71c3e1e9c13347b98ce624ec33c8740862b365c6fa8621097a0fb420e8dfd0cf2297418a47518ea2299a3d8c3ed0e91157666d8ce514ca2b2c36b860484cb12cc132454d9bc2299c34087b0862b111c49d8314884715342ae43159d4639e4746842281ab059c18a80d48f631a3c1f3873a88470e7c21147af84c6154c0f9473b9bea0fb439d47ab9d0a1eaa3d6c0a91cf218d47468ea48f5729ac73883630c751ea66d18d8f15b61c4c3c047a7902a02a23cdce791d461e663ec878f834e1e3629e80a907651e1e53087b7043d00265158008895326dc56b84a88f03365c31084bd0c891106148828f14d6197c50d84408d7b29746fe893b1cf20efc40086350d791cee338873a8ed737f42ed829b04da18ea33acd8f1bea1c4c6cb8593032e12f415586748ec7098c1b746098d1618223b0c2a9102d164e2a185928eb7150c39c45ff9d0a3a8c7528e991d361f8c74684450bfd1cee33c873a8ea30fb433985db0ceb09b433a453183ca14c23a4c6730bb6191231bc68b0c6d1d0673c827506b2200429ac1e50a69184e33c86390cfe1ddc0f28a5d088e184a39dc7770ce91af60548267035a0d8c1cf46819b46150c33546758cfe29740f284470a6309bc75185308c8f1ddc322c67914ba18ee33f84470c6f0794309cea30a6b099c298c635015114563098ea084eb09d434043bf84ea3a4a1cfc9df0d010d664ef8e928583380c70c42ab9c0219d213bce011c31094629a8646846f14d432241e59dae18da0d3ced70c7502a676b80a880170aac11b81e5192a0bb41cf8ccf0a8a2a5456d86151c02385c52e89df1d2233945658d971b560e146f48dfd1c26069c73c8e8d1d4a14f41df800b0c8a13442b583e70ce219e434581ad04a20d64780425184a209dc28a8a68801f003c160416f81c605ba22ac09d14d10c9e344889880431154533401b8042006a00ac327002903161e180c48763003c1d8430d87ee0c321e4c3170d79067e0cf8a6485270fdc14941b188d606c2099c3c9026502de05780b687ef0954298421f843e2982087c10f07ed0bce23b82f28e27363c38945e98c0237a217dc93305f513165328cdb0aee17a21a9c8db098a21aa1a7ca67050e1adc1a9834e8c73363c6d185430c711cde44888568e27365c045470f8ae2298a385c88b1006220a1d4ca6907520402318c70b0e261c3a25ecdf50c6212f470046219bea19d43388e0107da377c36544bd8b26188425e463f8f8e18fc53b45e19d323a6c3e387e30a96236c4ba897310c20de42b386e100d701ac2f0468f9b4619bc38d432586420c9434a43d38a1e0f4a0bfc17f0d1d19a633486108cfb0c84192867c8e5736646d580768e530e2c22b471f99e6081c678471b8a861852387ca93113d14e66c786010a7212f2178c2f1034d1bfe5338de107da2b92375c6cb0eed199663c866484bf166c12f41d383f6074a1e9c3c507a51b9617a85588237046c534468d99ba1a34532441f8eae107a368c4571bd5131674c8e9b0f8e25cc49443d3863213141e9441f883e05b235ec2c30d791b2e6cb86c68d1b2c7c34646c78ada12b2327c09f1a0d1876411864e81d3322c53180e90a8e1872353c0e90d4b322c5318c0717e623d42a385e48137299466e8409013517fe2ff8e788d1b33942acc40915950bce14782f2863b29844df858d101a15640b6417f863a29a20bccc9f194205e40bf889e8d0f112c66387da8d0701d41f84413816615f2082c1050825117649583a108b919a630686658c06115a330c84b0b0a05b218ac3151591196647a85328c9f1fcc3464455924a1152320ca6108ce24522f2cc070bca187231fce9912e63a6a228c46d08a10bc66fa82f0832f1ce4310819684cb09541328c788c7b29ac0b386d9018e094a074cc8b01d112b630a84ad0c43) (ReplayFast.packedGroup 6 0xddc1b9846f0192116a04dc09b08ad06b62ec8a630ae224cc1a886fb0b6e2094521409599162fcc0348c0711ea151c00584091c3e29a401e8e6f0a8637842598cc7012609943ed8d07152a18e46c781150d020f9c5338da3199e298c5308c770b0e0e2c30284571b3218046f4860f0582297404a8de114ce298c3198df50c423a141f6830f0c1a19e425184470d1624ec3088e790c5a1454752878e812b337429488731cf20efc1f686730c2219e4316806b9d4a3a14390868b0a2a1e3a034c09d14d1002e412809514ce298c53280690c6637846638bf304ca333c683800b1916301c47a85470aba1c4c6f484b301261f6c54a803d1cde045434083e70f9e363c02885d90b02298c53287cf0ae227344ca8a69061e387c6d18adb1d0a0c5474d87e30a96053c24a86e106f201aa04ace1f14ce298c53280690c660fb46fa8de1198e2fcc1328ccf1a0e002c6458c0711ea151c2ae87131bd237f449d84b301261f6c54a86390eee297401e8e6f1cf20efc08a868107ce0aac33c80511d0a10743458e8d1d4a069c1d980a90a7a3a7c28a89cd104a1134308836b0c1a31e43944069813a29a2005ccdb14ca387c01e8e6f17e6331c1328d071b46363c2a18de100a2299c6678c8b14c6298463b858705da18143898de900d2301c319873111ea37d422b8e8507da37f4306893b0c2239e43168515104a1a24140800a810b3a143044069813a29a201ecde117e612cc663809304ca1f6c6838a950c72045434083e700a2299c6678c8b14c613541b1803d1d560f944e689af104a298463c81d9071208d4176852f14d2387c3508699010a102448e824b0682176460381c903c2182c47a8cdd1bea0a4c29983ed055603340fd87770e26115c52e8de90c1e1834152893b0c2209d40344085807a014453189cd1c3e29a40ec852f19162fcc1f28c7905da299c5308eab06c612cc663809304ca1f6c6838a951b46363c56d8de1022a1a041f38ccf14ca336c2ae87131b2e37a4042809d14d10216603863311ea14cc6fa8621097a0fb46fe8a5d12760a9413a80690c22183422b81fb0dae13d2034ce7b077e200431a81ad04ce025c054403d904a29a428881df021a119c11a80cf14ce0f2409a8641010a076c0c883cb0d2e192c3518335014601a404a803c83b7077c1e48c8b17e631e41768a63198e09946838ccf14ca336c2ae8de10e2637a46c78d9703be033c11a810d0c8231e470f836317e612cc663809304ca1f6c6838a951b462b6c08a868107ce299c6458a631d0a0fe4603863311ea37d431084bd0a660fb46fe8a5d12760a9407982751d46069c1d980a90a7a1f6473d86110c1a115c0fd841909e90216086846709aa003411a80cf030a24741a081db075a028c14683cf099e100c18b82d9010a1ada20cc7df15cd0fe604e8a688793298c344855b03be298c53489cd021a08d40288a67079207341a08063039229ec2ec854f0de61abc1c8823e8793298c4e6805114ca0dac04e8a688723188c108436b830e156c4df8a63072215c43e785cb0ed1077e0ef841d14cd077e41281de85f7069c74f878c83bf29842ad8051137e29a470f8de1198e2fcc1328ccf1a0e322c63b82ed14c6161c30287131bd20d8c2a184b301261f6c54a86391b1e045434083e71b461a24227836b08120274603857111ea0e2c0ef8457047e183c160839119ba14a443983c90bb20bea1e4ce8514ba03cc7518df50c4207441528e7b0cfe1e621c8ca630f9e17642c0436b94c2156c53189bf0d12113c4e68a65030e08fc22a87cf0bb216020efca610ab606ac27e86f71122077a140ca610ab626fc22787d104e21da415c856909fa1bdc0efc5f10b110146535801906d6299c53584d50d7e29a41c8850f050214bc70f8de117e612cc663809304ca1f6c6838a95199e298c5308587191631dc17686050d1e1a2475581150d020f9c0288da307f2077c04d872b1bd20f221fcca630d122994397872d06de0b9a0efca63139a1cbc39681df0fa60b9a1c8cde11b46331c5f98265199e298c53085871a0e322c63b82ed0c0a0dac5338051050229ac1478a69074201741c8809b0e5637a45328e1f0966024c3ed8a950d1e3aac08a868107ce39c41b183d31d0a1ec21c8ca630d122734397872d09060e244dc8a6914c61764051841915f218f2140ca6306d60a04534436b86d6298c1c883e518f229847558558879339c45358e8506c61d421c8c3910a2229a21c8ca6314ce008c2c38bf30966331c04982650fb6341c54a8da31b1e2b6c6f081150d020f9c028819314d613546678c8b14d2387c04e80a10146301c47a85470c0a1c4c6f4839114ca0f2448e823d0092076c26743c994ce2fcc2598cc7012609943ed8d07152a378408a868107ce363c6d18adb004629a470f8ccf14c6161c645809d180e23d42a386050e2637a41c88a65081233742a18e7118ee0e2c22b860f0a5221cc73c83c914c602742b88a670046156c2ec89cd0d1226dc09282fa879337d41f684d91d0a002a1c8ce7114d6298c38b8e8505360d8c18a405180a20dae5548a6880a329ac00c805106d6299c53584d50d7e29821b5ca6300a229a41f282818ae2299c1d080a3014229ac23282c7079e094c4e680c712ba0ab41e4842906d5014653185c114ce29ac26a8a690142028c1e780511bc2331c5f98265199e))))) (q (q (q (ReplayFast.packedGroup 6 0x301c64585471a0e03546cc8409011606146d184b301261f6c54a866f022a1a043ad82351c3e29a44e68eab1b1e115c2a184df0ffa26bc6f586a101f629f41a08df5097a18840e78a5507da13b46fe8a5d0406077449d82a5053a03d444f81d0851b39e41df806b03ca099c47180a8850314241ff427f80460f94531426f8992138c18c8aec84a713ac23f848284970cf443b41ad835a09165548a6883c72b1c23f804f05cd06b67428e1f14d229ac1b184d51ce2008c7558bf30966331c04982651a0e04543ed8a950d02002c6d18ccf1916298c0d6802307ca298a0d6ca6118f21afc1768d8f0a862b6c39c809d180e23d406a87130b26026c2ba863306361d240d086d08137387c5348a6b06c639c404b87808047002c01181ad049609141628a6314d20c3c16383a1013617644ae8429139a02342c8813314c203444d88a61143215c44a0868903c613e446380ff10190916535846507860a3c12980c70489092e00581ad004629941258a630ae20b14534830f058e0e842ec80a10146297c4ae8429159e259409087a1139a02ac5308a1914c61f3c2b8832301ce199c1d88599092a03443fd8676815711b4055424b94d60f0c2328253018e0a3c122c50114d106b604e8a6882b3322c0ac8a628047002c5318a690a2206b401181eb14c204342b88245030a0d0411981c9049a0322122c00b0046091453182051432249453287cf0bb21604100424583d6298411a810d0ffa24941ae80cf104a04d42af8a70804729a453584010046026c099895c8047322c5f9800b08aa301c47a85470966331c04982650fb6341c54a8da31b1e2b6c08a86810a861ce40d68a6b124a333c5318a6519b611fc67281770ac2091423389cd009e2acc148879f0045091638988f51b46363c56d8c8b14c62fcc5308c770b0e13d422b8deb0aa60a6c12241ad94d2002c531824b03d6298408682050c6629941a081c90359092e5348a6314d6100422a863314ca026c099895c840b02745344201904a20f20f7ca6b1ce20d8c3cd41eb8ffa26fc3f54051936e1faa005c00b00a20f8c53141e197e619620efc77f07061dfc25087d106c220720edc8f5047106c6742868b1d1a3a940d3826f0b7a02a20d0ca65081233746638bf30cb207ea0bcca2d0b9d05de40e88bd0a65056639886c303f504ee40f81fa81eb39ec1df808480af24ec02b80f31cde0d8c31b40579cf20efc03585ff0a690116086823509aa119c02b810d046a033c01d80450d59026e08f895c801729a4554800a812b09d4298403d94aa28cc1d6820502ed002e531803d00a2002c04d89cd12820254414834d027502565338a69061e0e84145894114c602541cd84290bb2056405085d914c627342b882350f9e01a4000882f12ba28c41a688171476030c0a580f5155e28ca0acca65115205640e483410d42146a0acca6514ce25044e6857102022584315806d02d600c441289af03b228ec52481a1057220ec44782f302b104ee53482c3046a02844ae8a3101861fa207eca630ae21f3c42e89cd102e28ec0a5884902520bba07dca630d421a641a081c90c15026e0868a69058e11b44a08a6714c602542b883a101360c3c1cd8429076e02ac5328185068208cc0e480c881ab157406686e5117a0a4a055c5d914c627340868571046a1f3c4218069000220bc4ae8821102e019c52f80c302961a2400784dd0275026e53189cd0ae218cc4998a65068217640e4860b01f61a642ca88dd0615025604e8a68807b298c530803d07c901a653189cd040207c201ec8250016299c0288a690bb2298c1d082c7007a15c453089cd13621a241878429102e22040a5857114c2156c21a8891089e03fc0b6406795fa298a01ec09d14d1002e6f08bf30966331c04982651a0e04543ed8a950d020f9c0288a671b46322c5318d8f0c72150c01e8e6f00163aac1f289cd135e20945308c7903b20e2411a852f14d2387c350869900ce10241a0824b0bb20724603860b11ea37d414983ed05561ddc565826d14ba1c4c6f48dfd127639e41df80690392028c0508185046a07840f68a550186257400080d30b6a0e3c48b406999ba14cc0fd84570c1a18443168ea500d603f474f844d09a5019e005805114c6273470f81d90a5e322c5f983e518f20bb441289af07122984755803d1cde12cc663809304ca1f6c6838a951b46363c56d8de1022a1a041f38a67199e299466d855d0e26365c6f48067013a29a2033cc070c6615c447a87cf1bea188425e853307da37f41368a5d127639e41df85d910ba01a439785b507be0ae403383f080d32914524806880d73a14345406994ca20944d780d30fe620b4447888d0ae607ec742845715ca1822005c03d1cde2fcc2598cc7012609943ed8d07152a368c6c78adb1bc2045434083e714ce333c6458a6314d2387c005840900d2301c2b888f50a8e02540868341039201ac53485110016061404a810d068209341198a67036208d40348a630c6607840f781ed03d62954061895d0146028452f80d501561efa035ccdd19ca2b2c3898d971bd206b46fa8621097a0fb46fe867914ba24ec73c83bf14ce0c3c1f68df50bb204341a0824d039206c46838de1198e3a140468a5f09da3a34508895d04fe01ac151861100e618340bc809a81930c3c2ec81b1021a14440468a5f09da28444ae82a300e6) (q (ReplayFast.packedGroup 6 0x19141c2877701e2001a009ca610a122a241ff801310e104ee2a983fd02d104a62c9801881fb1c6c10b853881e3007446740ab8142028c140408b813a29a2042c81d117a078202fcc0711ea0cba01ac77f0bde1282017c925086e0c7200ccdf5097a0aac322400b94c600641f1800a8033002c00c8a6a8017002c531808b006a00bc4e6894100be02ac23f804f090603c44bd808481e3146c53140ab80be022c017894114c627340058a19004602ac11a80f10f9e11fc0278483035a03f401780ab14c6017c3e7800b08fe27340278483035a08d401a85710116250450c802302521a844bd80d30fea152453e8a33155e2494249412994c600bc04589410a3503f624d89250ffa26bc2a985e30d42034c538877b14fa179c2a4855f10b203f409e40f1813a29a2055c05f005e022c4a08a63139a002c53082530699017e02f80350016022c055899112f60212055ca63005e022c4a0851a810b24943fe85570e6d017e0118a6314ca002c534808b1432017c35086990d3e240c49287fd0b3e05a430380010926257409987c080bf298c017808b1282146a028c5d911ad00f652e8df515ca0212017c035001600f4028802f14c602ec06b810d046a27344c9897d132a0e740c387cf08fe013c57b870701e21bbc519891100bd00be5328051006a00f40868a690682072406b80bb001625f44ca80ab005e0e7202fc0d111d9014601a89950016022c01a8a69007a01444be89931282298c4e68a19013a15c43e781270bb2017c42e816d0ff6053c2bf40fb8276056203ec18d031e14244ab816680a300d44ca802314c600f4005808b006a29a407d8a65021a02742b883410392176450c89cd12fa06e4093802f073a24943fe84f30b46188c2cf85e30972186c02882fd00f900be01a803d021a29a4532809d14c6273411a85d9068207244c980670116002c017897d1282028c50c846d011a297c111850108520a441748b0081f704a40f5894114c61a24531810d0ae20d040e485d9058e27344be8af7024e03ec35586b10d5e29bc51f412994ca265453184eb0ae21f3c23f85cb0dba298c2b88a19139a25045248a4513260d54405890302d21fd436f8660807b002c2ec803c810b39ec1df8621054a0212055c9950ec900d65318035011627340ec403594c606fc005808b025229a404e80350f9e15c450c85d910ba24940288200806b11fc53187cf0ae205dc08682350a22286423682c712822734027867d0bb2297c028885d08b600b423e8485052202ac2418a63139a15c4456890301a61bc44888127036e00d40b6814f052902ae12d8191074e0cd4270849f0982029c037848905d20e6c21480aa82ef13ac23f8176837f04a4005808b14c62984275847f02ef250424189b1067504a6531808b025227340ec412994d204a45328a5f011a257450880a304461aec1488a63139a0004005808b1432008c4a089251392167c0694137823e04ca094c08b14c629844a0832681f706145318511021a08f42b880a1014607241e7843d00a6039c14284ce811709146838cc717e609946678c8b14c629a409b88f5011603ec47a8a631a0e331c5f98265199e322c2c386050a8e027460340fb98f20bb406a809d180d022e0458eab17e612cc663809304ca341c08a87db152a1a040118ddf07ce002c07d80231bbe2fcc2598cc7012609943ed8d07152a1a3c08a868107ce298c005808b026e073c7558c0714d2387c64588f50a8e074409486331bea0aac535809718f20d8c06782351ce2368c23b81bf03ba336c0bb8e850c8a1ddc13b8e091c1637f448f8de902b21caa0eeca6901420a02094cc7917e612cc663809304ca1f6c6838a9514d6033c11a8e1f14d239c408a868107ce002c53281a1025211dc0df80a1050107461f28a62839f027453441ad94c627343448af70d660e22094cd991b4636ac03b8de90d1e363c22b8128826f298c04583e514c1026e53583631c3e39c46f4809b0aea1d22094c3630c1e0b0452e8097025215d43dc41299bea1884306867910e61d0207dce850d1e368c3378e1f14d239c46c78713013637a42ba86730bb619e452e8a6b012e1eaa045ca6914d6002c02885d9007a002a028c0cf08ce08d40868a630ae2028405183cf0bb22734288805f14ca02341a083ff1422072422d802d05220a1441289250e66222c02881350abe29b4426897f0999017e0678467046a0434531809d0ae2028405183cf0bb227343e7804f08fe1604241805f0dde04d42af8911120607cc0b4800112ba1e841d880e70afa1fb4094405f94c615c405189cd064613fc0738001001e257201eca6314c21a242b889cd124a156c4db8825151e049415c803d0c4a091a01ec2b9113605b2011ca69004606b44a0800b14322fcc68385d91552027460388f504fe298463c803d14c629a404e827f14c208d42ec8023035a25040058a19139a013c23f8483061e017c1d08a61046a298c4e684df0ffa26bc3508a7d14661fa421480fc80bf027453189cd009e11fc24185d91282286424d89250ffa26bc2a986a10ef629c4481860710b2157c07e8136807b299466e81a1011629a41d0818514c208d44a08a1914c6273426f87fd135e209435080fb14fa0d043f481cf14aa0724126839b085213b40ee83af0f06258414e888b092a00f402f87c08117298c6638265199e) (ReplayFast.packedGroup 6 0x1f3c15a41839a0e363c259810f0a7608dc26583f70a8a2a542b58e1f19ba1a346cb856d032e1e0430082791915015611982a709da235403a830f110a0ddc0c183b5013a000c31285650c3e02c43e78055045e08ec2bd84268583176443542b794d60a6c53189510a3629ac484882514ca1c743e78a49135e082450d82b515e6248c22a829913ce1cd404181bf0d921c142c742b594d626bc39385d90b022a5c1d541d58aae21ac0ea84e6853b299438e85a10c4616bc3b987350b660dec437429b94d6298c412804c83c7078c481425f94d6286c53382eb0b4e249435488af0cae2b5c2a88a7082b729ac4d785fb10f205b4362898302aa25a44b7865704be056a0a8ca61136e1edc38a81508223114c08842998ae2154c41289af0f9e10144a487f3081a20b442c87ef05710a56069851a8223299c34985a7124a1fdc08842538b420e42041ca6b0d8a05b43fc808282a3156c3db815104a5032e0658a688527098c41285530122202423c405181760142143c9330ae212d43a6805181be0142142c4af02d1082e533892508fe082a01bc88b0572125401b41dd81be107a065c09714d6077413f850f01960f741ed895c84ff299c2d38202841b37d41f6820c84f702740ef427787ca31e20fecce5022500a653081fd005109a62f98a6084a705b42d08306805300a453041fd8ab620e40ea859b03f9091e1b18e6e83bb07742878a68848b0fb42ed421f87da19ca10bc9250ffa26bc386851d1059081e10387848407299c08c802083c72b5c4aa41e18b0224f20eec01303ba08d40f08a691642032a0f0ca67124a046450c8021086e018c17c820083bf301c35341dd83ba143c53441dd83be004c53081e114ce1f840ee41e194d2032c1ed83dd12b9077e534850f14d2131c15b41dd94ce20643fe89251432167c56b41db8ac612b20ebc2ff0ce2036e7388a6b06c611a406d405d94ce0a3c02e40c794ce0c3c1d08a6b09aa0b1c4ac8137018e0d3c4ae411597e604520e8c36914c9073e1ec895c822b23d408a41bf8c4a06fa044c625011107361e6895c837f159c47e41ad94ca13b436741878146257415a827a82ef14bc289413787422c6208accc718ee09546678a61052609a408a41219166112208acacb0706331c3028acb103e18c2088c70902d90196533830f09aa0d2c032816a81df0a1c4ae40cd813a29a2022ca63139a15c40fb890314c627340f1401380262aa45344035812608da006c4d507b2003451840138026002c01a8a6b14d20f64022813712b90116531800b002600d4022868914d60f0c53482d3136e0f64024855b14ca1f3c062821d022a176405180a112ba15c43d08121151a217407380ef130e0c8a045cde9062901761d0805c80930274534404594d60f0c24384d514c2011400680490222063416b4035806a29ac04b8a68806b29a40c3803514ce29ac0098a6308fe1f3c00585710922204c1f088f7027a04ea01ac01314c6002c6fa8e1f030e033447a8ddf17e612cc663809304ca1f6c11b8587191629ac4498c7705da333c17a803504e605dc6c7856b07ce0d8c5338e710a6e12446838c071d0a0f8430285b919b6365c31086010ada19e46f484bd0cfe37f452e844703de24ec178808b013505de0058a6b002603161e181770189061e532801300160f845354177823e1b8c0eb895c819b004c0058a6b14c2224c534408583921862009c0cd14c6004c3198084827b1cb410940cd813a29a204fc6890f6a1bd410f408597e6331c66e8a65081209946678ce5010a2b2c327405f97e6017a042c08507ca298a04dcbf3180e076a042ca6114ca29a40058a6b019a2fcc63c8a61013e341c5328a69013a301c0d08d99198e099466784b301261f6c2f6856d14d6033c11a800b046e09cc19c8085027a14e43008d8f012e3aac04d8a69076a08d426a800d061e07341a189050735026e6ef8e850135033653384d5001a0f640664159878a0d1c23a832a827b29a45308a8901420a02094cbf3053104562e5887b0b7d03f653584d50d7d03c61f6808b14cd036e30a8646800b31e45308cdb14ca001407d40cd81460ffa042c739032e0c1446c407d94c211dc03e4013801629a41da8e1f14c637d47558e7114d6331c5f98265199e12cc04987db046e322c0428a6307ca002c0098a6514c623d46638bf304ca333c66d8ce514d629a404b83631c3e28f47558e710966024c3ed82371916298463c82ed03be09cc04f8d07019a0ce422a8c07065e03ec6cc856d032e3a1407e8df5198e322c53182ab003219141c287771c12382c1c3808b123e0d84003408594ce37841f689dd1b1e0f942688a6118f20bb406d8c0711ea027c6838a9501aa15ac6cb86cb07ce0aac3bb867914ba0a9c1b18097073e079413380a90c6a3a8c1ac8e79127637f46f4860103420e2c282801d0fbe05745738cdb010a07ea06dc09d14d1022e38f89e5119d004e53183e5013e341c742808b11ea298c2b88c07081229ac534809706c6002c15383b5139a3aac7388a61046a033c078847f009e1f3c2c18013124a154c09d816910ea217c40187f110a61ccc35080da81e32fcc2598cc7012609943ed8a95022a298c6678c8b0a8e298406a833918f2387c0058cdd03420cbc6cc80f10ada065c3ce800700ee04a2078ce1f147a07ec6cc856d032e03f46fa82ab0032))) (q (ReplayFast.packedGroup 6 0x1f3c00189cd0ae2176404e885d0e4e049c33386890afa1c0437740b1939a146c0ec8a650f9e1c744d78825041227342b885d9013a217439387110cce1eec4f385b501a61fcc20681b510b205041f4407187b20ffa023c04d1492154c4d7820914ce0bac2d383c1115a22bc1be847901a626ac4cf89c50b090096524855304d226bc1048a650e3a29a41da80bd004a039c4a487f3105a011c19485c900ea13bc1b240298aa6286c2d3890302761e4c2f184a706f61692012ca650e3a16d4202802513ce1d9c05e402594d211fc0e78a66800702ec534809d0006298c0128a6b04c62504072817a804b29ac531826914d202fc00182630ba6009450d8029021a26bc4a0855300e2028c156895d000202c416840298052298a058c49d02d100a6535800304c6006e4a0861d0529000e0148a6b128226bc53480bf1436298c1348571139a043400180d701ba1b14095813907de15f2001c02914d629a401280bf14c609a4086809d003615c42a984ed1282097c4d78a1b0bb2028c05080030c46094c120822f039202c44b0861f127216ac038892c800729ac1348825135e0ae404187270e96208400182a90a4605741998a1080e305cc49880d1111100a6755801b104a150c6d180cb14d6250412f83ed1bea29a405f809d11ea301c70f8e6f1a0e363c5f984b309da298c28d83e5009a242434c8c7904aa0fdc29d8545046e134454a866b15b61ce433880290fc61e2c7428de10c2500a670f8e6f1bea032c535894104be0fb400d85431b46363c5f984b304aa14ec11b8a69013a23d460383f70a8a13443358d07152a2b6c39c86710cf2040406f8cdd124a33946f081130c721c4c3bb8ac314ba0a3200dca6b1282097c534830f017e00941da801b05a6046c1cd824900520e8c0868233021a0b4c1da84ed090e2304539846106ee090c0f3401b9a0e2fcc259807114d629a405f809d180e23d4065894104be006c1b8889f021e13946c785f9152a15ac15384ed11aa01d4539837b19ba3aac1f68e1f1d0a322c094868d1b2e15b40cb85d90366152c2d0862304a61cfc2d941b39bea19c46c78d970ada39bc3c086450c021ddc13c86cb18f224346f0407194d6250412f8a69017e009453182a714d609a41da830f135e13b446a8071139a028c0d986a1020e28c44cf87a50d7201ec2fe41b389da23540f68340817f29ac4a080cb017e299438e8a2f14d6286c50188b31162298c06cc02714c901ae6038bf30966322c13286a50a761514262852d00d502fe5348aa914c629a405f809d104a29ac53287cf1282101c4d7871d1436154c0c1810109de1cd40e08083105a03643f985d9004e16d41f840bf94d202745318a6b14ca29a43e785530306250415383b504be0c3c50d80bf023617644358825053a254a05fca6b14c6250405f86a10a3502fe5358a6304d2299453487cf076a250412f82a7061e154c0c1829d135e009450d80bf14d626bc393418394d625044d78a651436228423c85b50f7502fe412821d0bb2028404187a5000618942b280bf05be0db20adca6b104a0132035cd8f1b2e368c56d8713097a2974737854314ca15dc5f984b319b60944265856b0e72188433c88f51bea29ac3d48447089a01ac0f28267015218d47528e8d1cf22b0c17885f70cc902ee5548a68804b29a45548951004a02ec1318a6301cb29ac50d89af0aa6228423c40bb804a032c53480bb013a298c52f8a6b11ea301c4a88a1b0cba0f4409c8ca112e225ac74287e31cde2fcc755851b07ca26bc2a988250d3231e4450847901ca139c56f81830b6a198c3e7861a817700945348a6314d6286c53289510cba0f4409587cf0366297c5358a1b0a3626bc34f88a10b6a11e2025ca5f14d100965348a5f0049009e2a98948804b032c535802514d2012c04e826314c6154c0ad8cdd12a223d46038eab04be26bc70f8e6f1a0e363c5f984b303aa24940138de101ca29247428c8b04ca1a9421184e519ca044c54a8d970d9615ac2b681970bb2084405d87df06fe1f141a987b11bd2180413b8278842329ac50d80830c4616c449983bc83ab29ac012826312a226bc50d81d515ae195c1a48155106a12542ec83c683ab29ac534809d12a2009453189af1436176437489530c4616c449983bc82f72094143415b94362944458894880ab056c2fd899112a5012e01280cb14d6286c5328a51116222cc53185531291009e53589af1066123a012ceab0196254412f8e1f14d239bc5358d071b1e2fcc2598df507da0a6c53182b7013a301c47a817b056e298c4128a6b04d229a44a8825f054e13b446a807100ea0c3c442837b135e286c0ea821d0bb20094013804b00aa020c2d086230b661cfc10841d594d6254412f837b14360b044a985a10c4616cc39f895a82f7368c2a1851b07ca242434c8c7904aa0fdc29d8545046e134454a866b15b61ce4338867901be24946f086390eee2974276810119ba3394089871315860a32080c57114d6097c50d87cf053204042ec885c820315c441289cd14d626bc04182b90a06189441082a9028a0d9c2738b0e81bf150c6d18d8f17e612cc12a853b046e29ac534809d11ea301c1fb854509a219ac6838a9515b61ce42b880cb149226bc1048e1f1cde075439380df02f608ec66e8ce5159617641d582410f6608bc0e48101125e18fc74287a88477) (q (ReplayFast.packedGroup 6 0x39c51880bd12b901864288650803f29a4554801e804b33745f98c0707ee07f200fc01f00c220945318a69013a0a4c143401f94c6007c53086890f0e082403083271492150c6d18d071b1e2fcc25985dd0a7608dc265866b0f6e0884381858718ee027c6fa80251ce2387c00188f50bee378422a83e7180e19c41fb86790a8a2a5431c877714ba23d463b8e711c3e341c0658bf31d0a111c0388ac30e260974645401f80c22fcc0018a69013e007c132809d0d4a043412b8c0714c6009470f80cb017210044ae40b99d0a150c6d18d8f17e612cc132853b046e1514268866b1a0e2a5456d8739191623d46fa8e7114ce377c05a85f70c72337463c82ab19ca19e40898d970e2612f46f48a5d1bfa111c03882f11276115c7048e0b0702177c13c401f813e37d403085431b46298c0128e711c3e000c68380cb1b1e2fcc2598a6519b615dc3e78251099619ac132853b08962a5456d8739016a0fb43388679003e0274534401f8d4a007c2968c791b2e1c4c2fb84bd1586297473c83bf00e1007e73885431b46341c6c78cdb17e612cc532857704a2132c33582650a76112c54a8adb0e7237d405a83ed0ce219e44e6804f19160f0c742871d0aa623d460386a50a5a365c38984bd14ba111c0388ac305e2287c23f890308ae04ec0b487e5094e180c1548803037214140c48963003e11c205ac9cd14ce169c50f820a813f3a1403085431b46341c6c78bf30966298c06583e518f2095429d8237099619ac47a8a6914c2027c04e8c0707ee151454a8adb0e72000c48d83630aa63aac4e680251ce2387c3d480b50c7237842048acb19ca337423f804f02d200044ae40b58a86368c6838d8f09660f9463c82550a7608dc265866b07ee151454a8adb0e7237d41558eab1c3e19143d48777070e0e0444f8c8b04b9027e001836311ea01842a18da31a0e363c5f984b314c6032c1f28c7904aa14ec11b84cb0cd63aac0128e711c3e112c54a8adb0e723a143d4852d07ee11546034061817229843db806114c602d43448221013e098c56b811b02a1027e05c8a630196018453086890f0e1be43db8221136e156c05a809f0412098c2a98ad709520cb40a88a4912460c041c68303140502e60018a6300c2032405c891b008502e62a9826314ce169c4928a1f1156243c05c84790bb20442064ca6514c601843e780cb14ca1c742a9813d03a20cb43a28a5080c3298c00180c900c229841f089cd104a118a030ca630192036c534830f14c2299415d87b7076a1a2411080df05a6046c1cd80610749037e1f28a6080c301840a840db819229842fb8a668193000c53180c901af29a41da82a70aa6246c0218a670b4e249450f847b0bb2028c050895d10d6088c36c891700021bf454e80750522123425c88a708f2271a064ce850196000c5328a630f9e009401e40bb97e618040fd88f5065d00f65348a651126154c75583631a0e363c5f984b304ca14ec11b84cb08962a542b5871d191637d47388e1f0bb2027435280bb0a5a141400e879d1b2e27bc2b681970ce227342c0804f06c200f406d8379061e37844428a1f12061f7205dceab1b1e2fcc259853b046e132c2258a950ad6336c5328129163e14b46cb856d032e1e04300873107ca31e2058ce8506c619d2040ce8506c61cea038ce8506c619fc0f7403d94ce377c2d389250e12075a012ca63004a29a404e8071004a000c53182690ba600f40838042807b032c0128a63000600f413485d304ae010a038c29302f5010e53483d912b900f650d8a65080e29442a9832c804b29a4554803d12562494533845511ea301c53483ed1bc237d40018e1f1a0e363c5f984b314c609a401280a30142322c13286a70a76151411b84d1152a15ac1f3867100e218e43bb8a5d054a010c20083fe80873aac28d83e5121231e453480a10146299c22a8c07061e0fb46f08df51c3e341c27683ff062202041cb8a9d06ca010c1ba889f04ba1c4c56180f501761844117860d03da096422b407184d22494533807114d1009601e892514ce1154531857104d2000c4e68825135e23d460383ed1bc22bcc2a18df51c3e29a468380cb1b1e2fcc2598a6519b615dc3e782510996176405180a10b02322c13286a70a7614b467285451b2e1dfc2b681db0ad61ce410f877714ba0a940588269124a299c534830f054e087414f82cf0f4a28c401240b18e262b0c05f80c90802133c0738323037231e44ca86030161032675583e501ea31e433440bf8fbe1e743b440bb94ce29a40e281c7068a04cc07740b188ae18343088e851cf603cc0d8403d8162298c134803d021a08cc5348269021a000c2b883410392093405180a1079e154c134810d09da095c1ff80c91422088c15186bb008e0fac34c8260808f299c48182ea807b29a4058809d14c6146c4d785d90146028401e82691212000c31183ab048208bc0e4861b0b56034c00083fe807b1c9c5348a630162146c04e8eab04d2000c4e681d912120f9463c8c8b104a011c05080a31a0e363c5f984b304aa14ec11b84cb11ea301c1fb8545152a15ac524820901c61c7c3ce825d1b2e15b40cb803d00e2095c1ff8341000207b40348916807b337454c827903a600f43bd83c109622234115403d9b1e365c2b684bd1c3e29a41f68df51bc22b0c01e807108ad02c65318a69016229944d78269021a) (ReplayFast.packedGroup 6 0x6340c787a5043a20940d589af04e2336c0c88d071c3e37d46638d8f158639e42ec808b10ba1834393879d013500de04e8a630026000c0c889410a361a6475580631a0e2fcc2598cc70126061466d8a69031a063c3d2821d14ca26bc4128271045a2a541328ccf19ca2b2c6c78035099615ac6cb856d032e18840d58e1f1bea301c3e78571017612f452e82a5004a387c56180370bb2217446d40258ef611fc01240959bea1bfa045ce8d1d4a069c1d980a90a7a3a7c28a87e30c220fb417f8a66810329a410e81eb0dda299c148830f05a22572031ca63000606145328a69013a18ca001c00300c610bc53140638006298c1f1801280b319c43b540499d323a6c3f185e112ea24dc424400580ca39ba001c003000a0164005801314d2144402485d9023629844df855b104a213c434886310ce03fc1358a6114c61a240924059800a29841f28a6280af299c50c8578808729a41da82d30a22377c6f0830f14be25741cd833f0a41007e52e8ac3003d00361bd8a72800b000c0058a69000608d400985d9000a003408682d30a22224c48989af13a2028c52f81c9118211ac2308a6306fe010c0468233049a2574150842b00ae299c156824905a207fc21f829100b2295202bc941115628643fe8109114a03aa021c63314c90036534809d0086299c00285d914d2000c11a801300ae0f6400689130392298c1bf806312362572031c553046a244c0e480cf1542018c52a8a65027a16ec090832d15ae05a42068805040e2574575832880af010c6f08d071b1e2fcc2598003198e00d4265809303be151454a856b07ce23d46038a67000a3a1470f82350026032c737808b081210e45318c8b025203546cb86cb0c66337405d805f1bd2015c29788250099015e1228a5d043e19e47558d8f01021ec40e1844d00ae183c13b823881170014532863314c5020638f87e303f617a43d8404394d202740018013019600142ec808b14c6020448d85530ffa28644558925135e25040218021023a240447f88e911d6239c47082af14060ff400483bd01f2189c25584948117000c0098a190ffa00144558109124a0802040c55314321ff44558109135e299409e8a2f0b7611fc3e7824b02760dfc402816d0cce04fc2e1812f11dd00162ec8e851c3e29a400182351a0e363c5f984b3198e00d426580930026001408685111126046c48989af04f6274473780a3014207242a28a950ad602545328cdb19ca022c4a08235021a29a428889d11226072450c80eb0f82298c2b880808117299c6f083e714c6017c2b8856110ba365c2b68825139a06ac138872711b607ec0938601132a022a002ca69013a001204ac2a7076a02342768649122e07a42d6408188fe217410b8997130e07dc56b406194ba007e1528036800b007c002891b0102000c0028a630aa6007c48d80131282249428d877b0d32217c481813b00860182040c04314cd01862ce8020800b000c00f83631a0e363c5f984b3198e00d4265809303be151454a856b180e3aac6fa8e851c3e032c66d8ce5000a299400180131282249423f8a630a361dec34c8024800b299c6f083ed07ce19c4531805f0ac2365c365877714ba0a9401b8ac30b9a0f94002403781e618dc2978094804b217c09d401f9a0e363c5f984b30006331c01a84cb0126077c2a28a950ad623d46038eab054e37d42ec8e851c3e29a400980cb1cde2aa40128037081213b45318c8b025203546cb856d032e188433c80611cde387c5f984b3198e024c0ef8545152a301c47a8a63191604a406a8d8f1b2e15b401a84cb0ad6065c3108679002626bc4a08eab1d0a286407582f7003e004c50c87c114c61f3c0f0401f99ba02ec3c084bd1d32113452e8975088e0d5c34586b503ca31e41338239003d01865338de107da235436580750eee29740bb84471d323a6c3f1868b12ea079413380a90c6a3a947468e79158602ec66e87cf07e100de0658025148a29245348e6f1a0e363c5f984b30006331c01a84cb0126077c2a28a950ad623d46038eab1bea1764742801314ca298c3e7803714ca298c3e780030026176450c87c103c100de5338de1061e0fb41f3867107ca160463c85e115be05dc06a86ea804b000c0098a63104a013200fc2f10f59000e531801f129e253404f8025003e298c3d78002804b29843db8221136e156c41289cd09ce094c01b80610865000e00180bd003e246c412894d129e298c534802518f21edc2ad8689136e0f940b784e70bee0dbc082803714ce05c44958821061e0b6c567402594d2027404f8d0717e6095400180bd0196007c48d8a63128239c45998e1f14d2301c56f85e50aa607cc0128eab017210044ae40258a86368c6c78bf30966095429d8237099619ac56f85e50a8a2a5456d873911ea02c4040847f004902f604f8a63003e299438e8825139a2ccc104855302f21f3c0f980bd080a16d433389eb0b8a07043288a3b125e1dbc4d4882d02921d5c2ab8705037d027e00f8a630f5e298c001809f07c2035c1f28a60813f007c531809f14c21edc2ad8689136e032424c408194ce378430a80808193299453483b50aa61f3c2fb80bd03e6299c369859b061e0e942fe8acf05a6118a05eca650e3a154c0f984050b6a27ac29f409f94d2007c0018a650e3a298c2a987cf03e605c423f84050b6a299c4f5853f07b2)))) (q (q (ReplayFast.packedGroup 6 0x17c0bb85d90b020122040ca6707da37d46f08bf30966099429d8c0711ea03a42a28237152a09cc34083e70ce2368c645800319b614b4347805f00822b0c395860305ba141400e8a4e80e3000c29789dd00f627342b88a69061e0e845248a450f9e250409b80a500e210a403481f11406259436f8a290eb218a4209806a80f729a40018829105e01a409b40778006264c4ca82c7014a10a4165404d94d2299c50d871d128205fc3608a63000601c441482c7009901c6001801f074204dc2148069028e225a035ca69000604dc05286e080c709cc2a64055919e083c02a40598146297c4ae82230d760004148805909fd0186162895c80b3195433b40199bea0aac32280190eee01dc1c3838101e2227c0034055800e012e3bb8385022e0102019c8d10066139c2e8404781fa299a012ca69003f2aa44ee400d836e05a2001c00d044e000a006c0030322000c1128003030a0034012801f14a62992006c003030a00342a18da31a0e363c5f984b314c6011c1f28c7904aa14ec11b84cb0cd61a1c54a8adb0e7200947428a650f9e007c70f8eab0412000c0c98a69143e24942ec809d0782160456f85e504020d8c29687a91ce21dec28f83e90dcd011e00181850006064c012801f14c629944e6882514d2287c05a85710aa6013c3e7847f061e240c0b4813b0eea1f943f88803055210f4093843102da1d641dc829c808329741528040803f007c5344041851a091c030401f819a007c0c28002807b209410489330e1e298c4e6893f11020a4c004864d11160b3424a85a10b6216cc30b87c506b5007e00f8a650c66298a00fc2051bc200342a18da31a0e363c5f984b3008231e412a853b046e132c33583e711ea301c56f85d70a8a2a5431c801f004a000c0c28a6707da37d433887771ce209b45358de11a0e14b43898e851bd20d8c1068059088e3aac0388e1f1585007e53383ed1bea00346f08d0717e612cc0208c7904aa14ec47a8c0715be175c2a28a950c721ddc2a18da31b1e08dc265866b07ce19c401280031c3e00f4755804706c6061400f4047807a3aac025403d80aa24ac006882514c6299c1878003007a011c0cc819b05b610a43b088d2808f011c01eca6707da37d40068de11a0e2fcc259804118f2095429d88f5180e2b7c2eb8545152a18e43bb85431b46363c11b84cb0cd60f9c3388a631c3e29741528025000639bc0c28e1f0412299c1878df51a0e299429687cf0e263a1456180f30bb239e42c08e8d00923a9401e405594ce0fb46fa800d1bc2341c5f984b3008231e412a853b11ea301c56f85d70a8a2a5431c87770a86368c6c78237099619ac1f386711c3e009400180550006018c0c2804680c7298c0128003030a26bc2a9882514ca1f3c0c1826b0bb2160202aceab00960d8c0c2801f8a5a1c4c742801e8097341c70f8003030a00340128e8500d5011e0208a6108ce0d8c0868a6707da37d40068de11a0e2fcc2598c7904aa14ec47a8c0715be175c2a28a950c721ddc2a18da31b1e08dc265866b07ce19c453189af1c3e29741528825004a000c5328cdb0a5a1c4c7428ac301e63a8c01e8e8d1cf6025422b81a91916157c02280bf0e6101163e785d90b010106001818508aa299c1f68df51bc200342a18da31a0e363c66d8bf309660094532857704a2132c33583e70ce2298c70f8003032601142ad87b7136e1a240b788250cbe286c02086f703ba08fa022ce710cf2156c4db804507ca161c60388f5021e3a1429d8687152a18e43bb8a5d088e01c456187130a5a1a92022c7b70d1205bc535865f1282286c02088bf0dee107a01ec27505f50036006804b004a29842ec8684801b00341138002801b000c0c2802514ca000c006804b0322294a006ca69001a000c27082a7009624940128a1f023212ec1da83210e9e068c02a885b01461ae2006ca691d0a000c0c9802500962994006889314c6154c23f81f3007a14bc0c08699008900f60018193004a012c5318a65076a00a43e7803d001900a623f855303e6101c014830f008d003653589af0ffa2894529894114d20d2412f80630eea1e4c277800c80c7249445781e28097012c112800280ab12ec25b8313034629a43a783b512ba2b3c03d86fc809729a4533804b000606340e7404b8bb229a4001804b05aa0b3c3d0404b94c6000c2a9818514d20874012886b14d60ed4533830f1436012c4a089af0412000c0c98a6502b6101c3e782a714920a740c18055010605b457d8ad702aa16d4224873d13ce171a025c04b14d1017e6fa83ed0eed012e0258a67000629ac0c681cc8097298c5338003030a299428882d30f9e063401282691436064c449804b04d226bc4498a650f9e286c131821303a21d0c44480af01b1012e025830f076a0a9c291895d073616a414e82c112820a2403d89531326281a021c0fb17e6301c47a8532806f21b436a4025804a089c0014025802629a45318037004a002a01bc52f0a22209402640259d0a29a401b88250026000c0c68a69031e1e94021808114c231e44498e6f013a387c0318d0717e612cc66380930006061466d8a69031a063c3d2821d14ca004c4d7882504e208b454a8265199e33945658d8f006a132c2b58d970ada065c31086791916298c4e6805f009e07ec2e684bd14ba111c345802514c615c4001818514ca1f3c0098a6900c6) (q (ReplayFast.packedGroup 6 0x37d47428c8b008636642b686c700320aac74c8e9b089a1f8c222844312ea0152014c571076a0a9c4a08a19064a281c01985d9006e0d92013ca63000a000423f871d080e120c0198941139a0d345308a190006009c284807d08ee255c05a830f00e20a3c26a802908fe120c2b888ad1206139c069869a80531f74014810712b900a653080cf007602841cb895d0db20ec406080870805009e000894114c62734203800508fe120c1a68a61046a2864001804714c600a4002804b08fe22b4013404b880e11fc2418571139a1f3c175878b004e1c2c03540498ae2273423f87cf128228643ba83310ebe1d741a887c90afa24bc36f80b30e31011e53089cd0ffa26bc26f82e305c229f435081348083233c0254033928202dc51340298e3a298c00283b5005100760508a30800329a404e8a690002002c00e8001000a00cc020801314c2299400182c71432297c1f083b5090e0a9c31780a3044608c45678059052224ac2cf40418002002c5318001000a00740198a610026000c28880c50ae200e627587cf08fe26c44a08a1906aa120c481816911da103c3fa86df0cb621d442f884b139e12541a8810305fa203402040338016000c23682c70a22297c462400194d20014019800114d6000c2848039003a02d45314039809a2992019c5f714c100060028047003a0bac5348a5f003a00cc53180050072242c21780010e4a22b406989cd1506000c0188a68808f242c530400194c6001400e8033007229945348941143e00045318005003a00cc01c8a6514d2011c1eb804c808f00740198a63000a00e4485842f115e22b40698a83000629a44e6803080031dd434a879102ca25f400083d700990006086800308da299453482c70a22273450f85a708b600b4148884b08ba058405080a3008e1e241408001063e28dc02d842909ee053c10d8816808f1e8c050895d050214ac498403188da144408682c708b62994276804d046a06141a082a304fa072453d826102ea10440d6816b006205f42444039921629843e7871d14d2273450f8039021a000c236840708fe120c3e78a69058e27342b88a83115a240c02280d309ce06dc52f80468073096c3f28a5f021a000c2368a69058e144450f85a708b600e401680e70522117403b80a3063e003c111404794d2144450f85a708b601a4093802d159e05b4148892b09b612940ab8650806700145318047006629940018a690a22008c1eb804c808f242c53040338e3a000c50f8941080e29a428880c514be008c53087b70cbe26c411487790065008e15f8894803b007404e8a68803b007453583c300060a3c0028a690a220b1c030811f00a5007600e8022808315542c4402380060094005401d94c6001400e8a650006250453483a1061e1444163842900c215c42ec8a5f02e60664011811f1262298406887b7088226c41aa8a7f00a622fc46888c711da125c54884fa804729940018a6900c2066452f810d1262095c06886a8803b1f3c23f871d00060b142038a69004a0e841878511058e0e6c0308429008a15c44e684830bb2028452f8821023e01fc43e814b02da0aa43ab865d0fce08a40c68a6104821e5c236888701862454210805c800b001404e8a68800b06ec5348a671a0e2fcc25982650a76301c47a80e90a8a2a546f0802314c6322c094801d007e1a3c02f83ed1bea08dc139868107ce19c40028a6b06c639c47428041000a29ac00183c3018d010675581771c3e018a00ec00500261c742bb8a630f9e299c1f68df51bc22fcc25982650a76301c47a80e90a8a08dc6838a9504e6008c34083e70ce229ac1b18e711d0a000c00e89cd009e1f3c533830f00060e842b88a6b051e0f0c163807708520d442da85af09061b6c40b88470d12263c0a28a6109ae0854030401d9d56387c03d801d02ee1ddc3478acb0082273464585870d120c341c48af70d6631da020c0fd14c1007653380030742008c0028a6b06c639c46838bf30966099429d8c0711ea03a42a28a95046e3a140318acb0082141400e8064808300145f98c0711ea322c001830d008e31da011ca6914ce007c001400594d201247558a6707da37d46f08d0717e612cc132853b180e23d40748545152a08dc1398a63191604a4011803f06720f9c3388cdd14ca3a14001806d0a5e387c00f8da30d1e017c52e8041054a2b0c3958a6700060e847558c8b11ea301c5f983e518f209e4282801d089a001431d404994d2008c53284ed14ce298c001806d058e01244c28993132a029409b800b00c224e452f811f01c206640338931037a07e201fccdd19ca29943468acb007e14143ef810a80db298c03689cd03b101b60118a6514ce000c024800b14c601b40018a6700462994162804c80db2984344855b0b15017624b86cd00e50136046895c80930b1415384870d222572011c02314d100fe66388f5180e2fcc06a81148047299c01f8023003e000a01fc9411a0e322c5338a631d0a000c50d871d009a14bc4ee8a691c3e0e8418789cd00ee3aac03d834d14c231e403882c9010213b4024800314ce0c3c1d08d0711ea301c5f9825d0516227c1cb803f00d901260248e6f00ba0a02024c003009a29a45318a671d0a341c29789dd07420c3c4e680771d560fb46fa8de117e612cc132853b180e23d40748545046e2a54139868107ce19c452287cf0d1e) (ReplayFast.packedGroup 6 0xd7c11984750016093426080a101460af41da892d014e07a42408458801300045348009012e29aa004ca631282146a002c001000e2994531800514d2143c0068a6b0d120564530400594d2000428780050002001c5328a69001a0564535400581da29841aa80170f6e00040038a6509c6298c0ce8a69001a29ac1e98a67143e169c499857104c607cc0028a63002e03b40048a610002001c5328a69001a29ac1e98a67078a067445584e3143e169c4e689330ae200640018a6914c6298400b826306aa07cc000800714ca003453583d314ce0024455893303921f14051818702e6067c24184ff003a01d428c8517101227a419b401986a201d457a81b90dba202c093854f01ce054c159842d124e248421d830114ee1e540d74005800a1c8c329802505c9003653189cd01da24cc2b880170002001c53284e304c6286c0ce800d003200a400f8a670b4e046420d89010056007c533841b0002046400b85a714c6098c0068029128200244e685710cba11e405685d5106215bc1738389148a27dc4d3812702461f14114824f0bea117a015c16d005607241a8814309d21db403a87230cae21fc57a88e5056217ac22f402b8c4a29940ce89cd09c617641de84f10a82120c07b40298d320e54069401f94d20004003850f14ca0284051802880330374028400d8bb2298c076801704c60064533841b01a6286c00081191202001c532819d126615c4271800d14c6005c131801914ce106c06980010232169c4a08a1b001227342b88479015a20c41738389148a269c093801f08e5003646b830b092a07241de84f10a82120c006401f8f8a093a00dc7b70ba10066534801f0005005e0008a690a1e29a4009800114c6005c53382030b3a006a00bc001000e2994271867b006e2962003ca690002001c1ee83db12b9001e00080070a1e0fea007c9cd0ae225e451d400794d2001c000809714d5001e53480ed000e18cc53140078006001c000829707aa299c50c811901da13841908a630f9e003c0118885054e102c2ec83b514c2005c1b285710efa1a0a007ca67000e11fc531800b080e120c21780010642138400182c7052e0f540c887d7093e006426084c3038e072c530803b021a08f423e8485146601bc053400794d2298c00380ed0c65001e0008003001e0af40768a6314ce046427082a70bb20c841da836500ea2b3c4958006802f005c53340078f9e25045338a1908fe160c30d8571139a1894314862706a224dc43a8007133e049c01c88fa801f0004534800f07ba0f6c4ae400f800206440008a6309c2299c534850f064212fc23f800b080e120c0198003039600ac16185d914c208d400080ed139a15c43e7894108fe04640018581001e1a840698a33006a0652007c1b901ce003c4ae402b8bb203b45338a630c6629a423f800b080e120c2d3871d00020c842878033139a15c43e78a190232000c01d802b0522251c1cc845d124e24841cd8429104202243e68961029a125c18486270be2199c32e822b025a165a01dc00101da0114530823509c227342b887cf128211fc08c800300761a8400380d314660aa436f84dd084900ee27081b901ce028405187bf001e059a01cc8b50775005e3fd89191095003e00b8107001d009e0138a688053062c13740158a1a00a2004c935001100460088014805f059c141807880530f540114021821a1142000c0cd0042002c01080010079001613184830009009e284895c804b0ac407381f503f20d42010c02914ca000c0108a6b14d2009c01280210bee004a013c0ab14c10096001802514cd00862488001007222ac50c8a63004e2984344803b1202249402b8021005e23ac470839280770094001402794c600e45348003004e00ec01280028077286400089250ffa167c00d4039800600945334037814229a2014ca69013a00043198a62804f0af4288846d14be2312002c0911012001200ec68904c61d8c17340198cbe26c425788ec800b098c142400194d200645308001002617dc00240198032000c0008a6b0156299200cca630002004c00180fd01690006534809d0001001e34c80d309061522000ca630002001c4a08526800f2aa4003800b14c609a4531801d000e29940028003015627344a08a190d5220944d784150e8e053c0528356800f0004531800707ca2982003c003000200140128ddf1c3e0c1400e8a6519ba341c47a8c071d56298c6fa8e8517e612cc20480ab191609940748e6f0252108c27285ed007e0ce41f383e518f2009c66381a11b3215b4363801905563a6474d844d0fc611140038040804f28643fe89250b3e169c4a08a190ffa26bc2a983490bc50076013800b003a001453187cf139a15c4014847f0b061d4c3aa87c906a221d42a44029800a0004531847f003a1f3c2c18029148a29240248a6300022734002847f128222b406984de803b009c00e800a8067273401d401d800a11fc0008a63139a010c11a8a630ae200044e68003000a11fc3e789410066142423b80cf003a013c2c1834d00fa04d401b8a328067298c002800317e6009c66381df1a0e15c40128ddf060a336c737803918f22b7c2ae80328087298401dc68909d6120c28340378abe17644ae89110b020ec44818169006b039c36f877080672fcc259809303be151454a803504e60ce41f380050002387c47a8c071d56))) (q (q (ReplayFast.packedGroup 3 0x9c1f980e10349003e029801114d626c432f858d128229bc0b683a9038e0212006c291136225041fa808e801329a40008005052e0f5400180090046002a004ca6700020464076800500060f54010802d0522251c4908927143e169c22e884b002a298c2b8842f058e001c5328321085217640558a6b1282288c006897f132e04c402d848b001e057c004400d8002000c002800707aa00843de8321006100260b18218800b0004002850f14d10016002800107f62c845344005800a29a4004827f00010026535809700010016534800714ca000453180090d3a06743448a610d42001427180030642143c59083a70682) (ReplayFast.packedGroup 2 0x29845328321082e0ed44208acf0142028c02c892b0b3a00ba006ca690bb200240028001000e2994271819d0642127c00182c714ce003c08f801500020024530800d0022190a00ac41714d5003e0768a6100360014000800707aa298c2b88a6509c60674190849f0d1210bc00182c70f6e0a5c007800d14d6)) (q (ReplayFast.packedGroup 1 0x600080050006142c534400394d2000c000800507aa001c53284e30cf5000e534800500020024006800707aa299c08c80131432002c2438003058e) (ReplayFast.packedGroup 0 0x809914d1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808400400a00000000000a000000000000080008000000820400008000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808400400a00000000000a000000000000080008000000820400008000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808400400a00000000000a000000000000080008000000820400008000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [27, 46, 53, 59, 87, 103, 157, 159, 205, 207, 218, 230, 235, 243] 0x808400400a00000000000a000000000000080008000000820400008000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ false
    have hv : Q7.OrbitH7.ext p d 13 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 23 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j5.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

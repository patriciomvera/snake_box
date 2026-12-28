import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1857032aa)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xba16c2981b) (leaf 0x1f23643c859))) (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19222443885) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x19e32c6388f)) (.fork (leaf 0xfe1c43786b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1c62cc51883) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x202304588a1)) (.fork (leaf 0x1c619c32863) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23bc768d1)) (.fork (leaf 0x16e25c43817) (leaf 0x11361f43c)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xf21dc34859) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x5b036)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1458da)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1be1842f857) (leaf 0xb0559232))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1a625c4a893) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfa1e43a865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x1ce2a453827) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b232462849)) (.fork (leaf 0xf21a432829) (leaf 0x120810))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1141df)) (.fork (leaf 0xfe1dc3785f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x19e23c2780f)) (.fork (leaf 0x1762dc59833) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [98, 108, 36] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1f22e45a899)) (.fork (leaf 0xc21742681d) (leaf 0x1722dc548a7))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d239c648a9)) (.fork (leaf 0x19a2744688b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1e238468851)) (.fork (leaf 0xe21bc34851) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x2023f47a8ed)) (.fork (leaf 0x16a2b452885) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1ca32462885)) (.fork (leaf 0xee1a433863) (leaf 0x11e88c))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xe218428849) (leaf 0x1201c02803)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1822fc5b83f)) (.fork (leaf 0x1c21842f851) (leaf 0xb6d662ca))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3c47686d)) (.fork (leaf 0x16a25449885) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1f23846c8d5)) (.fork (leaf 0xfe1e43b837) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x1da334658c5)) (.fork (leaf 0xe21b43582d) (leaf 0x122814))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23a45c879)) (.fork (leaf 0x1c23045089d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c234450861)) (.fork (leaf 0x14624c42883) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1762ac1d82b)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x1706d95b0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [21, 29, 85, 93] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x2b3)) (leaf 0x1722dc54899)) (.fork (leaf 0xfa1842e85b) (leaf 0x19a31446885))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x15226444809) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1a233464851)) (.fork (leaf 0xfe1c43784f) (leaf 0x124898))) (.fork (.fork (leaf 0x820fc18821) (leaf 0x1181fb)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12d6534a4))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x400608be1782e058040)) (.fork (leaf 0xd219431845) (leaf 0xbe57523a))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1e23b4688b1)) (.fork (leaf 0x14226444819) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1f43d86b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf3)) (.fork (leaf 0x1622bc5388f) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1be1fc2f857) (leaf 0x11a884))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1a62cc4d893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1d432835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1d22c4548a5) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1d633c668cb)) (.fork (leaf 0xf61b435863) (leaf 0x121812))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1f23d4748d9)) (.fork (leaf 0x17e27c4d88f) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1c23746c861)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x14226410819)) (.fork (leaf 0x1722d452835) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 112 [110, 108, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1ba1f42e81d) (leaf 0x1fa3b46e8cd))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f23c4748a9)) (.fork (leaf 0x19a2b44e88d) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b2354698c5)) (.fork (leaf 0xe21a428831) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0xca12422805) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21a433849) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1422744d81d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1fe3846f8db)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb21240c809)) (.fork (leaf 0x16e2d459893) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x118a2f)) (.fork (leaf 0x1c218428821) (leaf 0xb956b2d4))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1aa2744a885) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f236464899)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe55c3250))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x2023f4788e1)) (.fork (leaf 0x1762b45582b) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1da3344684d)) (.fork (leaf 0x1da1f43886d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1c62ac528a3) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xc216424819) (leaf 0xc216428849)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [62, 14, 110] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(prev h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1578fe)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xb614c2581b) (leaf 0x1f23a43c869))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1922a444885) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1e2384688cf)) (.fork (leaf 0xfe1c437867) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x15229451885) (leaf 0x12c6514a0))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x1c619c31823) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23bc58871)) (.fork (leaf 0x1b22644b819) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f636c6989b)) (.fork (leaf 0x1f21e43a869) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc3)) (.fork (leaf 0x1622b44682d) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1be1fc3085f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xe210418829) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1a626c4b893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xf21d432835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1622a453889) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xe21a424829) (leaf 0xca58d240))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1f23dc74879)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1c237c6c8a1)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1322540c815)) (.fork (leaf 0x16a2cc52835) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [52, 60, 116, 124] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 24 [20, 32, 56] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1f22e454899)) (.fork (leaf 0x1ba1842e81d) (leaf 0x1822fc5c8b7))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x15a27446885) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b635c69853)) (.fork (leaf 0x1e21c437831) (leaf 0x12581a))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1ca2d452885) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ca33462845)) (.fork (leaf 0xde19c31827) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1d43685d) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x11221404805)) (.fork (leaf 0x1e2304588a9) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x1c21842e821) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1da394668ad)) (.fork (leaf 0x16a2644a885) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f23846c8c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x2023fc708c1)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1da3446688d)) (.fork (leaf 0xe21b43284d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c230450899) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1ca38c51863)) (.fork (leaf 0x3105209411822042804) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1ee2dc59837) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 92 [84, 76, 124] (by decide))⟩,⟨(up h 46 [48, 14, 110] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 48 [46, 16, 112] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x2bb)) (leaf 0x1822e45a899)) (.fork (leaf 0xc21742a84d) (leaf 0x1722d44c895))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19623c45883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e234466851)) (.fork (leaf 0x1de1c43782f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x16a2a452885) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ca334648c5)) (.fork (leaf 0xea19431825) (leaf 0xc057923a))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x17627c4e89b) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1fa3846e8d5)) (.fork (leaf 0xfa1ec3583b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc214426811) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x17e2bc5388f) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1822fc5d83f)) (.fork (leaf 0x1c21842f85d) (leaf 0xb4d622c2))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13225449885) (leaf 0x10c611420)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b235c64899)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1921a424809) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1622a444829) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b63346584b)) (.fork (leaf 0xde1ac3182b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23d45c879)) (.fork (leaf 0x1c23045089f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x1c236468861)) (.fork (leaf 0x14621c42883) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1c628c31823)) (.fork (leaf 0x1ea2d44a835) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 48 [47, 46, 112] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1be1842f85b) (leaf 0x2023f47c8f5))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f23a454869)) (.fork (leaf 0x1a22444788d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ba35469895)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x16e2a453887) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x19231c43847)) (.fork (leaf 0xf21c434865) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6b85f)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0xb215429845) (leaf 0xda1341680d)) (.fork (leaf 0x1762d459833) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1822fc50841)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x11c888))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16e2644b893) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1ba36c698cb)) (.fork (leaf 0x10c177) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023e4708c1)) (.fork (leaf 0x1762ac4582b) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1b43282d) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1c62cc538a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x1560ac1180b) (leaf 0x1da394718a5)) (.fork (leaf 0x18e23c44887) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xf216424819) (leaf 0xe21b42884d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(pinD h 3 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 5, 85] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x188f0a2ac)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf617c2d853) (leaf 0x1ce38c33863))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x15226444885) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1a233c668c9)) (.fork (leaf 0xe21bc3582f) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (leaf 0x11e0440780b) (leaf 0x20230458841)) (.fork (leaf 0x1c619431823) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1422644b895) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1f636c698cb)) (.fork (leaf 0x1f21e43b859) (leaf 0x1298a2))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x60040)) (.fork (leaf 0x1da2c4568a5) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1be1842f84f) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1a625449883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xfa1e43a835) (leaf 0x12689c))) (.fork (.fork (leaf 0x10c145) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1d22a4538a5) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xf21c434829) (leaf 0xc958b240))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23dc7a879)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c237c6e8d9)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xea15429845) (leaf 0x3a06c0a813)) (.fork (leaf 0x16e2cc49833) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 5, 71] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 89 [91, 73, 25] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x1f23045c8a9)) (.fork (leaf 0xfa1842e81d) (leaf 0x1e23a4588a9))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2744888d) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b635469853)) (.fork (leaf 0xe21bc28831) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1ca2b452885) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1aa33462885)) (.fork (leaf 0xee1bc33863) (leaf 0xc257d23c))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62744d81b) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1fa1f43d86d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x3205404805)) (.fork (leaf 0x1822c456831) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xc21742c851) (leaf 0x11b886))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2744c895) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1b235464899)) (.fork (leaf 0xf21dc2b837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1da3346584d)) (.fork (leaf 0xda1ac2682d) (leaf 0xd0599244))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1c22844e821) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ce39471863)) (.fork (leaf 0x14621441803) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x16a2cc1a833)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(up h 92 [96, 84, 124] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(pinD h 2 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x2b7)) (leaf 0x1f22e45b899)) (.fork (leaf 0xba16c2681d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x15623c4688b) (leaf 0x1005f925e)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1c234466891)) (.fork (leaf 0x1de1fc3886f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12de544a6))))) (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xea1b432863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1b226444819) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1f43d83b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213424811) (leaf 0x2702e03c04005006)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1822fc5d89f)) (.fork (leaf 0xc217c2e851) (leaf 0xb4561234))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x10be10266)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1ea1f43a835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1d22e4588a9) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d636c668cb)) (.fork (leaf 0xf61bc35863) (leaf 0xccd92242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x1822844f89d) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x1c237468861)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12d82a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc21741081d)) (.fork (leaf 0x16a2944a835) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 26 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 84 [88, 92, 116] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1f62fc5d89b)) (.fork (leaf 0xfe1842f85b) (leaf 0x2023e4788e9))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1f23a4648a9)) (.fork (leaf 0x11518d) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1b235469895)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x16e2bc548a7) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ae32463847)) (.fork (leaf 0xf21a433849) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2844e895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3846f85f)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x11e22c0780b)) (.fork (leaf 0x1762d4598a3) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1822fc58841)) (.fork (leaf 0x380400610bc16028020) (leaf 0xba56d2d8))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1f23644c859)) (.fork (leaf 0x106a0b) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x2023f4708c1)) (.fork (leaf 0x1762bc5582b) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1da1c43684d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1c629451883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3105209411822042882) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x19a32c2684b)) (.fork (leaf 0x1ee2dc53897) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x158880)) (leaf 0x1822e45b899)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x19231444885))) (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de39c718a7)) (.fork (leaf 0x1922a448889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1e2344668c9)) (.fork (leaf 0xe21bc3382f) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x10b13f) (leaf 0x10f1fb)) (.fork (leaf 0x15a29451885) (leaf 0x12ce524a2))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x400608be1782c050040)) (.fork (leaf 0xda1a432863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1b22644a819) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3846e8db)) (.fork (leaf 0x1f21e434859) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe214427849) (leaf 0x6604c)) (.fork (leaf 0x1da2b44682d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1be1fc2f85b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1621c418829) (leaf 0x1d638c658ab)) (.fork (leaf 0x1a62cc4b893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1ea1e43a835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce12423807) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a453889) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21a424829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1f23dc6c879)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0x1c237c68861)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13225c0c817)) (.fork (leaf 0x16a2cc4a835) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(pinD h 63 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 24 [20, 56, 88] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x17e2ec5989b)) (.fork (leaf 0xfa1742a81d) (leaf 0x1a2334648c5))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1d2394648a9)) (.fork (leaf 0x13a2344280d) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b634c49853)) (.fork (leaf 0x1e21c436851) (leaf 0xdadae24a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1161a5) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1422744d88d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3746685d)) (.fork (leaf 0x1fa1f43a85d) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x9a11406805)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15aeae55a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x1101bf)) (.fork (leaf 0x1c21842c851) (leaf 0xb85692d0))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10f617268)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23846c899)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x128820))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023f47c8e1)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1da3346288d)) (.fork (leaf 0xfa1c43684d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1c230450891) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ce38c51863)) (.fork (leaf 0x3105209411021441004) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xa213424845)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(prev h 2 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 27 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x2bf)) (leaf 0x1722d454899)) (.fork (leaf 0xc21742a81d) (leaf 0x1822e450899))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13a23445885) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1c234464851)) (.fork (leaf 0xe21bc36869) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x16a2a452825) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x19a32462845)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x13a26c4981b) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1fa3846e8cd)) (.fork (leaf 0xfe1ec3583b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xe214426811) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1822c4578a9) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1822fc5b89f)) (.fork (leaf 0xc217c2c821) (leaf 0xb5d642c6))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x13a25449885) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1e43b867) (leaf 0x12781e))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d63346584b)) (.fork (leaf 0xd618c2582b) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023e45c879)) (.fork (leaf 0x1822844e899) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c236450861)) (.fork (leaf 0x14622c42883) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xe21a418829)) (.fork (leaf 0x17e2dc598a7) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(start h 7 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1f62ec5989b)) (.fork (leaf 0xfe1842f857) (leaf 0x119802))) (.fork (.fork (leaf 0x620b414811) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1622844888f) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ea35469895)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x16e2a453827) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1ce35c63847)) (.fork (leaf 0xe21a432829) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1181f7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1fe37c4f85f)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x12c828))) (.fork (.fork (leaf 0xb215429815) (leaf 0x13e23c0f80f)) (.fork (leaf 0x1762dc598a3) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822e4588a1)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xbb56f238))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x114a27)) (.fork (leaf 0x16e25c49817) (leaf 0x112e1e26a)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21dc3a859) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x42004)) (.fork (leaf 0x1da2c4568ab) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1b42682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1c62cc558a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ea394718a5)) (.fork (leaf 0x18e23c43883) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1ae34c2b853)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 8] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 96 [92, 88, 80] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 3 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 28 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x15687c)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xbe16c2984b) (leaf 0x1ca38c32863))) (.fork (.fork (leaf 0xda0b415825) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19224444885) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21bc3584f) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fe3ec758db)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1822c450841)) (.fork (leaf 0x1c61ac32863) (leaf 0xbc571238))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1be36c6989b)) (.fork (leaf 0x1f21e43b869) (leaf 0x129822))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x5d03a)) (.fork (leaf 0x1da2b45582d) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1f62ec5589b)) (.fork (leaf 0xfe1842f84f) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1a626c4a893) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c698c7)) (.fork (leaf 0xfa1e43a855) (leaf 0x12681c))) (.fork (.fork (leaf 0x107145) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1622a4538a5) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xf21c434849) (leaf 0x120890))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x1ba2744681d) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x116a2b)) (.fork (leaf 0xfe1dc3783f) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xba15429815) (leaf 0x3205c0a813)) (.fork (leaf 0x16e2cc51893) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 61 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 89 [91, 81, 73] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1822e454899)) (.fork (leaf 0x1ba1842e84d) (leaf 0x1822e4588a9))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23c4748e5)) (.fork (leaf 0x19a2b44688b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ae35469853)) (.fork (leaf 0xe21bc34831) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1306594b0))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x19231442845)) (.fork (leaf 0xd219c31827) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1762744d81b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1fa1f43d875) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xe214424811) (leaf 0x10a20c02803)) (.fork (leaf 0x1e2304588ad) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1c21842f821) (leaf 0x11b806))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13a2644a885) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf21dc33837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1da3346588d)) (.fork (leaf 0xfa1b43582d) (leaf 0x122894))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23645c879)) (.fork (leaf 0x1822844e821) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x12621441803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xe21b41882d)) (.fork (leaf 0x16e2cc53897) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 92 [96, 84, 76] (by decide))⟩,⟨(up h 46 [48, 38, 110] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x2b5)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xc21742d81d) (leaf 0x1d232454889))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1922a444809) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1e2384688cd)) (.fork (leaf 0xfe1c43782f) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x2023f47d8ed)) (.fork (leaf 0x15a2a452885) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xd219431825) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23b458871)) (.fork (leaf 0x1b22844c819) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1f43d85b) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214426849) (leaf 0x7f07e)) (.fork (leaf 0x17e2c45788f) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc217c2e859) (leaf 0xb3d60234))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1a62cc49883) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1622a452829) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x19e3346584b)) (.fork (leaf 0xda1ac3182b) (leaf 0x121892))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23d474879)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0x1c2374688a1)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ea2d452895) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xc217c2d84f) (leaf 0x2023e4708d9))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1e23a4648a9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1e21c428831) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x15229c51827) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1ae32463887)) (.fork (leaf 0xe21a433829) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1322240c809)) (.fork (leaf 0x16e2d459833) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822fc588a1)) (.fork (leaf 0x380400610b816028020) (leaf 0xb9d6c2d6))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1131ed)) (.fork (leaf 0x13a25442815) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f236464859)) (.fork (leaf 0x105177) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023f4788c1)) (.fork (leaf 0x1d62b45582b) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21b42682d) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1c62cc528a3) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xe21a428849)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(prev h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x18c7112ae)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xf616c2981b) (leaf 0x15229444885))) (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de39c718c7)) (.fork (leaf 0x15222442809) (leaf 0xfddf425e)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21bc3384f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x10613f) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0x400608be1702c050040)) (.fork (leaf 0x1c61ac31823) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1b22844c895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1f21e43a859) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x64048)) (.fork (leaf 0x15a2944682d) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1be1842f81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xe20c414811) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1a625c49883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be35c69897)) (.fork (leaf 0xf21d42a835) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1d22c4548a7) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x360680c918c31044048)) (.fork (leaf 0x1d21c434849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c237c6c861)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2d459895) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 22 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 24 [20, 8, 56] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x17e2ec598ab)) (.fork (leaf 0xba1542681d) (leaf 0x1f23dc5c8b7))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19a27446885) (leaf 0x104e02262)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1ae34c49853)) (.fork (leaf 0xe21b434851) (leaf 0x12589a))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x3483905a0ac14a28842024) (leaf 0x13165b4b4))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x19a31442845)) (.fork (leaf 0xee19c31827) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1422744d895) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1fa3746689d)) (.fork (leaf 0x1fa1f43a86d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x5a09406805)) (.fork (leaf 0x1822c454831) (leaf 0x157ea854e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xc216428821) (leaf 0xb8569236))) (.fork (.fork (leaf 0x105133) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2644a885) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c236464899)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x2023f47c8f1)) (.fork (leaf 0x1762b4558a3) (leaf 0x143856))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1da3446684d)) (.fork (leaf 0xe21b43282d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x1822844c821) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d639c71863)) (.fork (leaf 0x3105209411821441004) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb215424819) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x17e2dc53897) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 24 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 82 [81, 86, 90, 66, 114, 18] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 2 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x2bd)) (leaf 0x1f23045c8b5)) (.fork (leaf 0xfa1842e855) (leaf 0x1722dc4c897))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1962ac4788b) (leaf 0x1015fb260)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e2384688c9)) (.fork (leaf 0x108a0f) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0x19a32462885)) (.fork (leaf 0xca18c22825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1762744d893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x790da1ac35061092)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x153ea053e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1822fc5b8af)) (.fork (leaf 0xc217c2c851) (leaf 0xb55632c4))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23646b899)) (.fork (leaf 0x108175) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x2023fc7e8f9)) (.fork (leaf 0x1d22c454829) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1d63346588b)) (.fork (leaf 0xf61ac3182b) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023e474879)) (.fork (leaf 0x1422744c891) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x2023846c861)) (.fork (leaf 0x10e21441803) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x15229c14827)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨(up h 46 [48, 42, 62] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 23 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1f62ec598ab)) (.fork (leaf 0xc217c2b84f) (leaf 0x2023fc7c8f7))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1de3b4758e3)) (.fork (leaf 0x14224447889) (leaf 0x108609264)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1aa34c62895)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1ae33c63847)) (.fork (leaf 0xe21a432849) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1422744681d) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1fe37c6785f)) (.fork (leaf 0xfe1ec3783f) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12223c0880f)) (.fork (leaf 0x16a2cc51893) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x2023045f841)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbad6e238))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1f63746d8d3)) (.fork (leaf 0xf21dc3a869) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023c4708c1)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1942682d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1c629c51883) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ea394718c5)) (.fork (leaf 0x14e23c43883) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x1aa34c2a853)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 25 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 3 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x15787e)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe16c2981b) (leaf 0x1d638c35863))) (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d239c718a7)) (.fork (leaf 0x19226444885) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1c2344678cd)) (.fork (leaf 0x1de1c43786b) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x20230450841)) (.fork (leaf 0x1c61ac33863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23bc68871)) (.fork (leaf 0x1422644b889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21d434859) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x43)) (.fork (leaf 0x1da2c45688d) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xfe1842f81f) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1a62cc4a893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c69897)) (.fork (leaf 0xf21d432855) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x15229c52829) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x1d21e438869) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1f23dc748d9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1a624c29813)) (.fork (leaf 0x1762cc51893) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1f23045c899)) (.fork (leaf 0x1ba1f43085d) (leaf 0x1f23a45c8a9))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2744888d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1aa34c49853)) (.fork (leaf 0x1e21c437851) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d47687d)) (.fork (leaf 0x15a29442825) (leaf 0x130e5a4b2))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1ca33462885)) (.fork (leaf 0xde19c31847) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x17626c4981b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1ba3546689d)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe218428811) (leaf 0x9211404805)) (.fork (leaf 0x1822c454891) (leaf 0x1576a754c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1c21842e851) (leaf 0xb7567236))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1fa3b47286d)) (.fork (leaf 0x1aa2744c895) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1dc33857) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x2023fc788c1)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1c436865) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x1822844c891) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1d639471863)) (.fork (leaf 0x12a22442883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1ee2dc59897) (leaf 0x173ee05be)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 92 [96, 76, 124] (by decide))⟩,⟨(up h 46 [48, 62, 110] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 48 [46, 40, 112] (by decide)),(inc h 2 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 66 [65, 68, 74] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11404805) (leaf 0x2b9)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xfa1742d81d) (leaf 0x1422744c895))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23c4748e7)) (.fork (leaf 0x15623c45883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c234466851)) (.fork (leaf 0x1de1c43784f) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x15a2a452825) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1aa334648c5)) (.fork (leaf 0xea19431845) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xec5d1254))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x670ae13c24045086)) (.fork (leaf 0x17e2bc5588f) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x1fe3045f8bb)) (.fork (leaf 0xc217c2e821) (leaf 0xb45612c0))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13a2644a893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1f23646b8c9)) (.fork (leaf 0xea1942a835) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x19214424809) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1d22c454889) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1b63346588b)) (.fork (leaf 0xde1ac3184b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23d46c879)) (.fork (leaf 0x1822844f899) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x1c2364688a1)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1422741081d)) (.fork (leaf 0x1ea2d452835) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 2 [4, 34, 66] (by decide)),(start h 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(up h 95 [96, 93, 127] (by decide))⟩,⟨(up h 48 [47, 46, 16] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xc217c2d81f) (leaf 0x2023f4788ed))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23a464869)) (.fork (leaf 0x1622444788d) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ba354698c5)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xca13422805) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1ce32463847)) (.fork (leaf 0xf21a433829) (leaf 0xc6585308))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1422744a81d) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xba1340e80d)) (.fork (leaf 0x1762d459893) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x2023045f8a1)) (.fork (leaf 0x380400610bc17028020) (leaf 0x11c808))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1aa2d44a885) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1be3746d8d3)) (.fork (leaf 0x108177) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023e4788c1)) (.fork (leaf 0x1762ac5182b) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1da1c43682d) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1c62ac538a3) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1da394718c5)) (.fork (leaf 0x12e23c44887) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xc21742884d)) (.fork (leaf 0x1ee2dc53837) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 3 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x18ff182b0)) (leaf 0x1f23045c8b7)) (.fork (leaf 0xc21742d84d) (leaf 0x13a25446885))) (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1922a44c889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233464891)) (.fork (leaf 0x1de1c437867) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x10ca17) (leaf 0x110a1f)) (.fork (leaf 0x16a29451885) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x400608be1782e050040)) (.fork (leaf 0xea1a432863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e23b474871)) (.fork (leaf 0x1b22844c889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23746d89d)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xeadce252))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x73)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2b81f) (leaf 0x11a804))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1a626c49883) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1d432855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1622a452889) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1b435863) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f23dc5c879)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1c23746c8a1)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xc216410819)) (.fork (leaf 0x1ea2d459835) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 63 7 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xfa1742681d) (leaf 0x1f23a46c8c9))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23c4748c9)) (.fork (leaf 0x19a2b446885) (leaf 0x105603404)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1e21c436831) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x19e32463847)) (.fork (leaf 0xf21c434867) (leaf 0xc458123c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ba2844e89b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3744e85d)) (.fork (leaf 0x1fa1f43685d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x11e21c07807)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15b6af55c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1171bf)) (.fork (leaf 0x1c21842c821) (leaf 0xb8d6a2d2))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fa3b45686d)) (.fork (leaf 0x16a2744a885) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1f23846c859)) (.fork (leaf 0xee19c2b837) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x2023f47c8c1)) (.fork (leaf 0x1d62ec568ab) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1c43682d) (leaf 0xd259d244))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1c629c528a3) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d638c51863)) (.fork (leaf 0x3105208c11021441004) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x19231c24847)) (.fork (leaf 0x17e2dc53837) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(prev h 2 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x63e)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xfa1842e84d) (leaf 0x1622b4548a5))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15a2744688b) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e234464851)) (.fork (leaf 0xe21bc36851) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1ca2a452885) (leaf 0x12fe584ae))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1aa32462885)) (.fork (leaf 0xde1a433863) (leaf 0x11e80c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1762744d88b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1c23746689d)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1822c4568a9) (leaf 0x1546a1540)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xc217c28821) (leaf 0xb65652c8))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x16a2744a893) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c23646a8c9)) (.fork (leaf 0xfe1e43b857) (leaf 0x12789e))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19a32c4584b)) (.fork (leaf 0xe21b43584d) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1f23a46c879)) (.fork (leaf 0x1822844e891) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x20238468861)) (.fork (leaf 0x11621441803) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x15a2ac1682b)) (.fork (leaf 0x17e2dc59897) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(finish h)⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc217c2b81f) (leaf 0x119882))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da3ac718cb)) (.fork (leaf 0x340580a012223044010) (leaf 0x108e0a412)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1ce2a453887) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b2344648c7)) (.fork (leaf 0xf21a432849) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x13a2544681d) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x1fe1fc3d85f) (leaf 0xf35df258))) (.fork (.fork (leaf 0xba15429845) (leaf 0x15e23c1780f)) (.fork (leaf 0x1762dc59893) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822e450841)) (.fork (leaf 0x2003085e0b816028020) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1e23bc768e9)) (.fork (leaf 0x16e27c4b817) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1be36c698cb)) (.fork (leaf 0x1f21e43b875) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x4e01c)) (.fork (leaf 0x1622b45582d) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c6588f)) (.fork (leaf 0x1da1f43682d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1c62ac51883) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x18e29c47887) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x1b634c2d853)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [99, 104, 108] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(up h 63 [61, 47, 127] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 96 [92, 80, 32] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x86c110c21f19b5086e10d822183ba332a10dc2170437088465d40138266004a10bc133042f086c65441338266085e0ed8c948267085c099c1d90267084c099cc7f02673204099cc77026731e4099cc6902673154099cc4f02672ea46284013802604ce10d8133844204ce0148133843e04ce0ee81339a8204ce07a81339a4204ce69f81339a5604ce6948133995204ce65d8133999604ce66d813399e204ce685813399d604ce676813399c204ce671813399b204ce6648133997204ce6538133993e04ce65081338266088e3598b7e81eb00a407ac21701eb076c07ac21b01eb088407ac1dd01eb087c07ac02501eb03d4111c107044733bc111cc7f04473424111cc950447348c111cca904473414111ccbb044733ac111cccb19b500a60148223843e3372014c029044707746664029844200a60148cbc8443086c110c2231959086e10d822183b6325a10dc21704370884642421783b2085e10d8c6a83b3318c0ecc1d918c9041e0838d108027004c10bc21f042f077410bc029042f088c10bc1db042f088410bcd25042f349c10bcd11042f009410bcd09042f03d410bccef042f337410bcccd042f32f410bccad042f325c10bcc83020f31dc083cbb318f103d668880f599c203d65e48ce2804b3444012ccf7004b2f3467c40138026009611180258052009610f802583ba00960ed80258436009668680259a1e009667b802599f200960838025992e00966568025997a0096666802599ba0096677802599e20096670802599b600966658025997600966548025992a009601280f598d603d663f80f581ea31da012cc63004b009463241078442041e10d81079906041e642810798f2041e6358107820e3192009c2170027087c009c1dd002700a4009c2230027076c009c2210027086c009c213002733cc009ccf500273384009ccdd00273334009ccbd002732ac009ccad0027327c009cc970027320c009cc85002731dc009cc6d0027004c112cc4f18a9088e0ed8223844a32620edcc8d03b7076c6474217843e085e10b8cde843f334410fc00319a5085e0ee8217842e333a0eeccc103bb077466142178052085e10b8cbe805308a4014c225005332bc014ccb10053327c014cc9900533234014c029191d085e10b821f845232ca10bc21f042f085c64e421f8446087e10f8c8a8447089c111c22318e9089e1158227844e3182115d01d0457406c6264229842e08a61128c9a842f087c10bc2171911087e111821f843e31ca111c2270447088c62f4227a036089e80c8c4a844b085c112c221190d085e10f8217842e31c210fc223043f087c62e4223a032088e80b8c488443085c110c21b18dd085e10f8217842e316a10fd017043f4054623421b842e086e1098c58842f405410bd0131889084e8098213a022310a107cfeb041f2e3c7f4400b80163b52103c00b1da508160058ed08407002c76741f59d9a002e5c38ec880130024005cc07001507ce00481f3980a002a003c009000f300c0054005800a001e5ff800683e300140f8cbfd000d07a600281e997f6001a0f3c00903cf2f640054003800a000e5e3800680030004001cbc10005078e00081e3977e000a0f0c00103c32ef400141dd800207765dd800283b700040edcbb50005076600081d9975e000a0eacb9103ab2e245cf41d3971e074e5c38b9c83a32e240e8cb91173507365c381cd971e2e620e5ca4d00150726525800a838f292400541c39486002a0e0ca41001506f651f800a836f28f400541b59422002a0d9ca0f001506c6506800a835b281c00541ab940a002a0d3c9f9001506764f8800a8337002c0cdc9ef00110666005819993d600220cbc00b032f27a400441938016064e4f28008831b26240034189930a001a0c3c97b000d06164bc80068307251400341819286001a0bfc92f000d05f6003817d924a00120bac00702eb248c00241719202000a0b2c7990005058e3c8800282c31bfc005415b8dfa002a0acc6fb0015055e37c800a82ab1bdc00541538dea002a0a8c6ef0015053e3278006829b1934003413d8c8a001a09cc619000504d62fe8002820f17dc001410589b60022080c4d9001103e626a800881ef12ac00440f189520022077c4990011037e24b800881ab002406ac48b0015034e00480d38906002a063c40b000902ee2038004816f101400240b388020012058c3ff000902be1fe8004815b0f5c00240ab87aa0012054c3d30009029e1e88004814b0f3c00240a3879a0012050c3cb0009027e1e48004813b0f14002409b8786001204cc3c10009025e1df8004812b0ef4002409387760012048c3b90009023e002808f876a001a046c005011b0ecc003408b800a022e1d8800681130014044c3af000d021e0028087875a001a042c3870001020e1c2800081030e04000407386fe0002038c22d000101be114800080db0624004406b830e0022034c183001101960bf800880c70564000406182ae000202fc155000101760a8800080b705340004059815e001202bc0ad00090156055800480a702a40024049814e0012022c0a5000900e60518004806b0284002403381360002018c099000100be0318000805b0184000402b80be0002014c05d0001009e02c8000804b00cc00040218062000200ec02f000100560168000802300ac000400f80520002006c0270001) (q (ReplayFast.packedGroup 6 0x10c653c843194f607521a7c731069d109e5c2842796f6109e3d1888888472df4211c62b0847226c2f4440d96da2b921fdc97307f70fec5c5440b9716102e44d840b8c12102e51a840b9216230a204c9ab0705100e2018f6e880f100c7b8440588063dca200c4011f7d100e7b5840383e23db2200cfb9080307cc7dd43758ede0dd21ffc43507ff104423c439f873e3e0a1fec39f1f090fce1cf8f8687b33e4c1ecc4491f290f5e7ec83d78a2a3f6a156c851055b215c156c859055b2e04156cb93055b158415643d596de2b921e9c41b078d0f4629f83d1879a0f3e003849c879b14241e6c50103a50f2e42b8890879321245c143c58cbe0f1633a81d0856b0ad45c043c38a8a0a0207ccb9301f3173407cc0f9078714240e943c18d460f060968b82877f2e141dfc6dd11110ef629f8bdc86c32e141b0c6e106c32de4444435f97160d7e1af836197e60d821ddc3eb07770f840e643b990a22242176c2ed07732b941dcc1ab0773288c0ea43b787d20ede1ef81cc876b16541dac5a1076b29ac1dacb6f16650ece5c283b396ca0ec642f8890813f2e4c04fc09f076302842e843af96de2b920dfc73d037f06fc5c043ad8dba22221d5c1ed0757139410e43a5931a0e964cc81d087470944145439f9efe0e7e0028f80873b18141cdc7090ecd0e663748399904622221cac4bf093903e62e680f981f217421c4c25105190e1e5be8387818a0e1e0cf8018870b26741c1ca6b16550e064d2893e86ff2d4c5c943758ed607521b9c96d01350dc606183718cd20dc63328371827e0dbe03a8b7c86db2ba41b6cc3b15c9026e4b8809b92ea026e5c5809b874211ca01ac03501370d6404dc09b08e50d8e003836394b60d8a078c0f103a50dae31588f286cf258c1b3c95703a1010e02183678c162df21a2c95506890d8e4538a0086b311d41acc47306b302a41acc0af03990d165c9834596b60d164b0834486af29b41abc4f517190d5623c835597ee11d21a7c73b03a90d2e33e87fe868b07441a2c9b1068b2bd45a94341943e0d0651581d4867f0b7c19fc2fb048d0cf62f88b7c866f2adc19bcaaf066f2e0419bc56d17250cbe05f82808647183c3ae4321884a0c8620f832196fe0c863188b8c863f00fc18ec0c502110c6e2a28b328633165c18ccb0917250c460f2831183da074a187c96f061f25b4187c969061f0424187c04d17150c365bf830d93460c364ce830d82860c2e03e8b8c8613174c5c9430787ce0c1e1ee81cc85fb17445c942f7970a0bde0b6888885e305bc178c17305df22245c242ed95d60bb661a8ae885d30d8c5c542e5a01e407a000c0011e950b8e0008f4885c300047a342cf80023d1207ac0f51c290b3607a8e12859703d470842c981ea383a162c0f51c190afe07a8e0a8027004c6d140f381e6363a15ec0f31b190aee0798d8a857303cc6c442b781e6361a110c2211ad10ace1108d66855308846b242a38442358a14fc2211ac100a60148d56853700a46aa4133826634e214bc1331a6d04c60988d02852704c468040c98192339a148c0c919c9087e10f8cd684f7087c66a41dd83ba331a138c1dd198904be0978cb680ff01fc652426d80fe328a0edc1db192509ae0ed8c9083b30764634426983b2319a109c21318ad099e1098c5484c74044620426197222aea12fcb870679093e5c9824f8a12093e2b385d284972df4125c01904972e8400d424791222e12011c02316f908f61598b80846f206c5764235971e1562119c4730467027c23b423181d208c605f823187c6043a117c763045b1ccc116c74103a908ae5c5822b865208ae1c8835a84532684595421b8a0e086e28781d283c702fc14340019e8200060008f4281eb381c07ac1e31c1100a609980299a7a00a601480f4842f03ac10bc0ed042f2e0410bc1cd042f1a0c10bc1e903a104ce0988133842e04ca014c217005300a46854131819204c60988ce8842f04c410bc21b19d9032667080c999c6030e06180c996fe032633980c981922df2099cd0702673474099cd1f026700946804131826204ce10f8cd8826304c4099c1dd199104c60978131842e32e2097c07f025f04cc653407f993e01fe650807b80fe01ee5bf807b8c5a01ee03d8b7c802703cc009c0131b2103ce6c180f383ce3612009c01301e700a4079c21b01e735fc079cd6d01e7089c079c12f01e73484079cd0901e7342c079ccf701e733ac079c0f319c104be110812f802604be099812f842e04be0ee812f843604be10f812f9afe04be113812f9b0204be6b4812f844a04be6aa812f9a7604be098812f994e04be65c812f825e08a6664822999b233b2113cd6f044f35b4113cbd11a2108966b782259ada08966a1822597ae3512097c133025f085c097c1dd025f087c097cd6f025f35b4097cd3b025f34f4097cd29025f34ac097cd1d025f341c097c131025f329c097ccb9025f3324097ccd9025f33a4097cce1025f338c097c12f044b1aac5bf41319a5604c669481319ade04c66b68131993e04c66508131826208963568b7e80270884009c0131ad508866ae822183c2357a009c0130443086c110c02904433564110cd5b0443350c110cd4504430884112cceb044b342c112c0f5044b34ec111cd2904472f4c69540f581ea3482110cd450443350c110cce104432f2c6714029843600a60148cf08437) (ReplayFast.packedGroup 6 0x123416c45718a8a2b922b7cb7f0adf105c2b7c125028915b61e18ae48acf030c2b3c66f0acf04242b3c03f16f9156606882868aab1c645be454d8c121536309854d96fa150605e810882a31d7c0a8c1510eb914f6518853b8f521d7224fcb7f093f01ec24fc62f093d14e61a7853983aa14e638487608a6f032c0e6453594ba2e321e4c71907931c441e4c71d07932df41e4c07504390dee1a7876686d31a841e4436597260d962ca8b82853705a4149c0bf021101b634d806d8d42074200fc191003f087400fc06d003d099e2f68b7c844f2e04113c1d5044f0d3c113c7c31001089638b82258e220a02110cb8d04431054110c37b04430d94110c3691729051e0588147818e051a109c0af042702ec0a341298b261742090cb7f02430484094c145025304a40e641db8c0a076e30581db8c12076e5c581db817e076e0b581db87e20422083c251020f0974083cb81020f204c083caad020f0d3c40040fb850203ee14480fb816a03ee24c80f3892a2e4a03fc1071a31004e009802981e600a61098029826200a60648029843e00a60ee8029825e00a603f802983b600a60ec802998fa00a663b8029805203ee6bd80fb9ada03ee14980fb81f633da109c213044304cc110c029044335ec110c2271a31084e01482139afa084e15982139af6084e1128d50820f041c109c02504270a4c68d4107820e084e0ec821398fa084e0ed821380fe084e097821383ba084e10f82138192084e0128cfc83b30764109c2130443098c110cc3f044330f4110c2670443313c110cba318a100a6110802980520a6e14b829b9a560a6e694829b853614d66a1853597a63512296c2431c310b9e29682e797060b9e29a82e7970a0b9e75182e785ce3a82296c52d0a6f2e4c29bcea30a6f219c75045359d4614d62428ea08a5b3a8c296c2f31d4114ae7b0852b83d23d8a293c5270a572dfc295cf8b0a5710a47c445279f16149e4d78f888a3b3ec428ec0071f6514667e1851989963f0228bcfc90a2f00247e5450f9ffa143e7ff850f8a1e14565808b828a1f3ffc287c4691ff914267f98509866e3fd224eca35093904fe1e68308812b2dfc04ac143012b04fc04acbc5012b11cc04ac477012b08cc04ac0950a0f02ec0e644a9866e12a655682fc89471e7c24744a19dae128644e8ed886430374190c0e31729072e24c82b083931c443ae41c1956a2baa0b9c3a102e70e5c0b9c3a902e707240b9c32102e72dfc0b9c173038310a40e0c1c10397136c5be41c196fe07065c581c1971a07060e081cb8396128644d84a191f2128603d84a1817e04fa190c50703930e5c0e4cb8d03930ea40e4c1c10393072c0e4c1c906431284190c4a506432cbc190c07b06432df4190c4a3064318c4190c32109532dfc254c1730951141e1cb850793562e32280c08f0a030234280c08909a5128e251850189de14060cf821c89ff1ffc5c044fd8c122df227cc1cd09f3029c2c742658f6609961328b8089ef064427bc1a5079913d6804900a85b70b6c5c144f18f6e13c63d884f189e22e02270c0bf09c10d361a68b9489e32e0c278c2f909e3099416d44ed850213b614584ed8aa613b612a81cc89d302e4274c14509d3016414144e78416139e13c843a89cb3694272c73d1b4d132e26584e5946e2e2a271c41309c710740e644e1809a042226fc5e916f913760ed807e89b72dfc26dc075095113661f78472870322941c044d784a211c21a8ced706a322ac76c43499dd20d26775834986920d461a88b9489a72dfc269c48d09a513565bf84d587ca135625384d3839a134e05c814489a31334268c41109a3106c268c49509a30734267c3db08e9133623b84cd88e613361f28494894b129425044c99706132612d84c9823e0b72263c3a1098f129c23944c1817213060688494897b2dfc25ec43b097b050c25ec0d1091912de33c84b78cf60742259c21d17c512ae03b84a9819a10ea253c3db094f0f9424642438486129e3d58b84894b2e34252cc1111f9128e3bd84a383de2e0a250c8f71719127e21d8487819a2df2090cb7f024302e4090c121028912162438484893b1c4c24dc6090eb90df62a28b3086f72e341bdc37b06fb2eb41be449990ae126642f84999706125e1288b80892b10d424ac43d0399124e2c4836c892302d4143448f8c1e123e51a875c891b047c246c125039906e65c181b985ae06e602c82da835f06e40d7c1af03a5122e128828889132344244c8db172d121e17d848790b22e0a182c6dd060b109421d42f385e60c161828487970a12164308b80890701f409f448196e6120652f8b2a825704ac240c3c1039911c60ca828a88df215c447446d96fa11b62f9846d981a17aa1bbc37717190c364d0830c838b07140e9446b80ea11ae212813e88d32be4234c5a11725119e5188467866e2bb2232c6e108f10de61bc8b8c88c31184232cba70045118e19b84638ac22bb2230cb7d08c300e4230c057003505260a48b7e88bf25cc21f445d821611765d2810e85630ac45c0445785b22e0a19acb8d066b0cd41bb4451833e11460d1845196fa1136302875c88972e4c225cb6508972ab4225c85f16a911265c9844985d611262b082fc888b2dfc222c6cb088b303c364443f945e2b9221dc13f16fd10de5c6843794a610de0e388fc8867207c576435b86b62e2a157c2af1701))) (q (ReplayFast.packedGroup 6 0x6f42fd44059e0a3c7a201cedd1dd90a4676e8ef283eb0a440fa42b99c7a14aa151ce3d0a3909a61348e2c84d737046ed421f9b3236aa0eecd991b6107660ee821e825f04bc0ecc51903b3145c0ecc26b03b313540ecc40702631014098c403026304c415c409b92da026a098c131054503260ec80c880ff076403f451b83b2170a097c1d9025d14660ec85188a2f076428b426b83b209aa26ac1d909a9101e0ec8406880b0764202440383b2100a15cc1d905710a8e0ec82a287e707641f943fd83b20ff2098c1d902610d0e4388abc8267146c1a1407f80fe04ca2e1c07f1a650fce1f98d2e87fb0ff469740c9819234ba098c0c90261143e2879004841f3f7c10742e785ce3f5a2dbc5b71fad0b3616685c28b6716cc2e140019e5600022d7cf2b0b5d171e79485ae8b433bfc78a400b80163b9a2cbc5a11dcd0b162cb82c48b1b163416245c59c6e393228ace371c9d03d66f680f4880337b428a40138026374a159c0131ba10a5e14b82b2826704cc20043f387e63452064c0c91a290ff606483fc8b77401c8054263989e098a1cfcc4f073d0b2e16585ba8b870b2c7cf45bf85963e62164c2c91f2d16ee1648f9a8193032467e407f819201fa1f9c0c907e5143e7fd850e841f3f9410742e79f560b9a2dbcfa905cd0b367ac82cc8b673d5c16640019e7e00022d7cf3d00010b8e79d82e28b5b3ce417142e19e6e0b822d5cf3505c10b3e79882ce80173b1c00545a19d8a002a103cec1040d081675e820484073ae410141f59d6a07d2162ce8f05890afe74582be856f3a1c15b429f9d0a0a7a2ccce83053d0a4673f82908b2f39a42e1458d9cce170a2c1ce650b8915ce73185c48acf39842e3452d9cbe171a295ce5d0bb5149e72d85da825f04bc2ee451d9cae1772097ce59025f04bc71d45199c7e04be0978e2a8a2f04bc71740f59c0603d228ace0501e909ee700827a8a1337fc13d42719bfa09c226ecdfb04e109b66fb826c84d7137413542699be609aa097c12f04d113766fa812f825e376226acddd025f04bc6df44079b8604be0978da8880b36b4097c12f1b2d100e0978d9a857b35e415e42bb9aee0aea15cc4030571087e6b982b8825f04bc10f4403825e35d2159cd53056510066a882b28553353415442a388020a8a0eecd49054504be0ee812e8803352c0eec1dd1a5904c60ee8d3080ff04c403f41dd83ba344a1fecd1703bb077467d43f383ba33fa0ecc1d909b90b9680682e484c730f4131439f987e098a107c509041f083c2c142e78a2e0b9e28c82e788020b9e7d7851c859b0b342cc42cb85961682164c2c90a4d0b3616683f285970b2c1fe42c985920e7a166c2cd1ef90b2e1658f7a85930b247bc42cd859a1012165c2cb080d0b261648402859b3d7c2d542cb9eba16b2164cf5b0a550b162db858c857f16ec2d742b78b7e16ca14fc5d30ba10a462ec82e681eb03d42cb427b859a1722138c2cb0b9509b616485de84d70b142f142698a5a09a66f882be843f35c415b412f9a8e0a7a064c12f019107760ee8290825f04bc10f41dd84d209ea097c12f03b909a61388269996a09a6136826998f609aa131c26904c7098c629446988d214521edc3db09a90a5614a8572873701341cd43058dd60c1224fc631093d153633285668927183c2a64451832a1142237c46f17090e562658492870307a41c04007800e0e521dcc3b917090e661cc8b8487a707a41e9421384262dfa0a3c14716fd19064488b8485bb0b745c142d785ae2e0a0c5c1e703150aae1558b808b9b17345c9463f909a2e0a31ec88f170918ee4468b848c73222c5c24637908a2e0a1aec35d171518d65a78b928c671b2c5bf401b80362df2316c7fb1701189e4258b828c4b200c5c0462390022e02310c7fd1701187e3638b7e8c3b23ec5c64217800619520f0c0db042d05760f0815c8b9f173c5c942d585aa2e0a2eac5d51725186e47c8b8c8c33001c5004261866e098230bc6c516fd17ce2f98b7c8bdf17bc5be414382862dfa0a2c14516fd0f1e0f483c6828305045bf401980322df230ac8c5171518464648b8a8c1b230c5c5460b96fe182e4d0860b8dc21b2a301c2570c071f045c046018ece18061ce86018c1604222ffcb850bff2de42ffcb850bff1b8444745fd81b617f605a810e8bf723cc5c645f9818a17e60208108863311a418cc319170517de51685f7944207522fac0d90beb03a40e645f183d224fa256c1f3095917b620f85eb872e11ca2f4c76f0bd3295c3c745e78a7e179e1de85e7899611320ecc1d918f914b62968e1a8bc714b470e45df8a5a387a2eece6b1cdd176e7358e708bb33a4c74b45d39d263a62173c2e71d4d17461738ea88a5714ac7b245278a4e3e322e5c52d1c4117262968e228b8f39ac73945c59cd639d22e1ce6b1ced16fe7498e9a8b773a4c74e45b79d263a7a2d9c2e71d5516be1738eac8b5b14ac7b345ab8a563da22d0c5271f1d16662938f908a3b14747db45198a323f1a28bc5171f9d165e2968e248b1b0b9c757450f8a1e4002014c0291b41160e7f78ff08a1314247fb4013802636ea191c81d06450c2e531830a814302b4050c0a1021d15ee0f5857b80ce12ca1cdc041073701441cdc39b16f915e64b68579902a2baa2bbca610aef29742bbc30b043915d62ee85758bb22e5a2b9cb830ae703a42b9c29d05b3) (q (ReplayFast.packedGroup 6 0x1382017c379005f0ddc017c02f00e701cc5ca467795ee2cc231bc9550c6f2584036425784ae18de128863688bf043c22fc67508bf117c5c5450b970a0902281c50b0a07140c0e94675821e19d65d881128ce703a4339c3e1021d199e0628667833e0a2a32fc03b172919663b2865998161d7a1c3cb7d070f01041c3c329070f01e41c346579706195e12c865783ca0b6a329ca4f0ca729641a7414d8c5a05360a686228ca307ec16d432b9dae0cae1958ed88c8f375c323c1ef1ba9191651a86468bcf03145be45df970a09021b8c3710bbf19945bf45dd90ae177624c85dd9706177617d823c88970f34225c21b0895172e19383ce8b731dec2dcc77703a916d619283c68b4b2e4c2d2c2f30b99153e1798b928a2f2e2c28bc39306b5136618b82ee89a71994269c66909a70dbc5bf41bb9b4e06ee0dd8da48863153c218c32d079d0d362a785dc868f0d1c1a641c583d613620dfc1bf03890f960f38430872b0e841ca43bd94562b92093cd2b024f049c694424d8dd2093612683bd8dba0ef637583bd983a0ef62da83bd96ee0ef626983bd83460ef651883bd8a660ef65bf83bd884a0ef626d83bd96fa0ef623983bd87ca0ef61fb83bd8ae20ef20a9c153067914060ab862c89a7168c26944e996fe13a603e84e98722025226cc0670439134e36e84d38dd6134e5bf84d3884a134e12684d38b6a134e26d84d396fa134e60e84d38c62134e0ca84d3817e0a021f2cb7f07cb11cc1f2c47707cb08cc1f2c09507cb02dc1f2c1cd07cb01f41f2c3e509a7145c5c6426796fa099e13384d3982217ca258caad09fd101e1a7875e877b13a45bf424d8dd20936375824d8dba09365bf824d884a093612683bd89b20ef65c583bd8b6a0ef62a283bd86e60ef62f383bd946a0ef626c83bd96fe0ef60d183bd89b60ef65be83bd877a0e561d48395872e0e521dec651077b02e414043958cae2e32126c5a5049b179c126c395049b1d4c126c3bd049b1ba4126c397049b2e34126c3a9049b1b74126c6eb049b3074126c395049b0934203cb8b080f2dfc203c425080f0dcc203c4db080f2df4203ca350cad0ef61ca83bd8dd20ef62da83bd8dba0ef65bf83bd884a0ef660e83bd8dd60ef623983bd88ee0ef611983bd877a101e05b84078b72101e5c9840796ca101e1248407848e101e20384b1893212c65c184b189a612c60498558849b2dfc126c425049b176c126c0b7049b093432243958dd60e5636e839596fe0e56212839586e60e562f38395983a0e561ca84b1910212c63a88ae4872b0e54258c6eb09631b74258cb7f09631094258c37309632e2c258ca3509633074258cb6f15c90e5637483958dd60e5636e839596fe0e5621283958bbe0e562da839581720e560a2839580ae0e5602c83958a020e565c183958b960e562ed839586e60e562f38395983a0e560d1839589b60e56141839596fa0e562a883958c0a0e56329839589960e562588395872a19663af8659972619662c8865983a619660fe8659837e062a329c3a10ca714fc329c2410ca5195e5c586578c0e195644d860c8ca311cc328c4770ca302dc18345e78dd6179e36e85e796fe179e21285e78bce194626d8b7c8c972874325464d84a60a2a322c5db0c8b0e84322c4730c8b0ef4322c6450ca1179e27785e68c9728a40ea45df8bb6177e1d085df816e177e23985df8466177a324c0c30c93033426f45e78bce08fa322c3db0c8b2e0c322c249080d179e3d585e78dd2179e36e85e796fe179e21285e7983a179e37585e7891e179e5c585e78bb6179e05b85e78c8a179e2f38b8289f30d9412340d181a213e22dac4ef0b6b16d4121461b895e186e25c81d28bc728cc19145bd80f616f603e85bd80ea16f22dac6dd0b6b1bac2dacc1d0b6b1ba42dac5e30b6b2dfc2dac4250b6b16d430dc4d90c372e2c30dc48f047d16d62da824283572b940d5c1ab15d516f626f85bd91362e322dac6e90b6b1b742dacb7f0b6b10942dac64d0b6b2e0c2dac5e30b6b30742dac6eb0b6b0dc42dac4db0b6b1f6c2dacb7d0b6b180c2dac7ad0b6b19542dacb770b6b18c42dac64b0b6b2e2c2dac5db0b6b16d42decb930b7b101c11d45b5970216d62c885b5898216d62de85b58b6a186e324861a8cab2df432acc1d0cab195432bcb8b0bcd1956247823e8bcf1ba42f3c6dd0bcf2dfc2f3c4250bcf30742f3c6eb0bcf176c2f3c3a10bcf09042f3c5e70ca7101c328c5b91725193e4c8864f94d62cda326c6e90c9b1b74326cb6f0c9b3074326c6eb0c9b166c326cb7f0c9b1094326c3730c9b1914326cae50c9b28d45c5464b92e210fa324c5510c9306bc11e464787422e2a322c3a10c8b0f6c23945d193721742321c0ad056918c6302853c8c370654146436394460d8a2f1c7190bc72df42f1c6dd0bc72dfc2f1c6eb0bc7109426d45df87ca07322eec32d078d176e23c85db97e211da2ecc331079d101e42b85d2822f017c08bc117080d174e5b282468a2f2e2c28bc9710a2f2e2c28bc89b0a2f28bc28bc6070a2d0aae02c82ab80920aaa2e8c9b703a1172e5bf85cb884a172e1d080948b9302dc0e645c3891a0b72295caa915e10d96428836590be0d9228ecb930a3b215c5c14519872e025226cc3a109b106162fd81858c3606160bf8185830a074228bc90d0c19135624a8407860e11e20dec61d037b) (ReplayFast.packedGroup 6 0x2d438ac1cd0e2b125438ac0a70e2b072c5c941df90be077e1b281df90a2077e5c981df9706077e22381df8886077e24a81df8372077e0ef87148f3b11cc3cec41b0f3b10443cec5f50f3b1e741ac47a582f61e961ae87a5814a1e960e687a5816a04223cec0550f3b01243cecb810f3b0d943cec85108ad1e6e265879b8b122b923c5cb850f17209417746f590521132175c2f305d70bac31e4613923e184e48d8472880310d423c42cb82120b2e021853c8263067c3ba412f8f160b2a028c61300a3014409740f58c2603d602881308027004c07a43fd80261002064c05101910fce02883f2857b01441fe41dd8c26077203fc07f0579146e028851a8b671e2c2d942cd8f160b32173c6f505cd087e309821e8b6f1bd42db45bf8f1616fa164c78b05911e663098d9c8f2f184c6cf4029805236e229ac4210a6b14d4214474d8e321d323cac8250a7910a62148795884a2caa3c9c7190a791e4640b850a896f209c25bc223096f094425bc499096f2e0425bcaad096f12dc27f478d81861e3633782808e870bcc3a1cb930e87217c3a1c8570e872e043a1c33f170518ce17782408c070a64087434b86962e022eccb8b0bb3226c3a142b396fe0ace0368632852f0cdc14bcaad061104065c98101955a18d2078c10101e10976337825d8e321f6a125cf190497237478b402b8b22074a00dc01b0057092c015c02b1729020e25d85d880230044041c0831729019603281d284470974111c6031705004e01480138566004e6de80138026088e6d2822397b6369a03fc05100ff01fc111cd450447350c111c223052d1be679686f98df23cba3c5cf750f170fdc7bb46f59fa61bd61ab8fd0805300a4309cd930c27068c6ca405198f2014602886139716184e3098c7680a331e4028c05118ed004e6db8012852f146c14b432b86561bd637a8b8a8d8701ec3614789871a14fa3c3c3f50ea91bfe41486ff82a21bfe3af86ff8dfe2bb226fc60909bd00be071802f81ba00be2fa802f813a00ba3bec2550ef9121e4b6848792ea1db2199c70916f9076e0ed8b7c844b1c4c112c48704490cc676b833186663b620d4c331035306a41e742d985b22e0a3c2c7f70f07002411e477f84e61dfa3c0c15904cd009e21d8027804e0512369c38d0da51dfe2a4877f84ee1dfe137877f88d21dfe1d1877f85161dfe5c1877f95ee1cba3bec0d905611dee0a8877b80861dee084877b87f61de62c58ae48eef04243bbc1130eef028c3bbc055039904fe09f8b928eeb0334140477380920ac23b7cb7d00330ca400c464d831e1932117c1a3045d04f62f7813d827a137a3b6c3910edb1084239475b87ee1d523acc42501351d5e0078b948eab10842f5475383ce0f323a8c3fb02111d3e576874f985e2baa3a6c1a305011d262178b8c8e8f063c14547458bea1cfa3a1c6090c191d0620b8741885a17d239fc6750e7f043c39fc96f0815120e2178482867b094c142414f829e0cf239bc1a10e67063c1e645e58bca1d92397cb930e5f1584397c253027d1cb6265853e8e57197c1ad47278e3e1c9e4538618803f007c5be4723806a042a1f2c3e504351c0e4d587038e062e3238ec3c108ad13ee0ff8dee897f13ec25f47179dd61c5e5f78ee886733b5c19cc3391db11c560f58b948e1f2fdc23c470b816a1c2e145870b80aa043a382c0c50e0b067c14045e78086179e30485e78bce0422381c3910df91c0638c837a8dff06d40ea46fd8d4a1bf64d08472897f12fc37ec5490dfb06842e546fb99ee1bee0758cf88df33c6437ccbf51e2d1bde5c686f78c5e1a9a37aced70deb228c76c46f3944a1bce450861884bf2e3412fcb7d04bf22ac12f46f1832a0a0235fc04d0d7d0b0616081488ddf159415846e794361b9e51381d48cfb0d3c5c045e598261d9a1bdc80706f50e7e33e81e084c70e7c131c5e504c51b9624686d08d871b0c21d46db8ec61b6e610875c8daf10ec36bcbd302951b4e281853e8da30524368cbb702891b363b386cd8eba1b36513834e8d971d9c365cc250ec11b2603386c982460522363c1cd0d8f096c14346c58d4a1b164ce86c593421b162418b8c8d831824360c0430d832e2c35fc3f902111ae620a86b98856073235ac39b02111ace1fa847286bf02ac0e640e58e36039638381d480430394010c02106bf07341afc09706bd197e025865e8d47243435145558086155602085558aaa1d72358c5f5021d1abe061861e8c6f0264246444596fe111631b84448ad72e042b5c5f50ad70ac42b5c56b03991aae02486ab81660732354caf716611a9e5c686a792160de2352c9af0d4b26b4352cb7f0d4710845c646a184aa124234fcaf70d3f2bcc34fc107170500261168009801206fa34ec3fb0d3b258434ec10f0d3b074434ec0050be91a6e5598aec8be3227c2f840ed81da073234cc3cd0b9d1a5e1fd869787e21a5e3408ae68d2b2bac34acc2715dd1a361cb8b8c8d132954344ca6503a9188e1a786239566188a340ca351715054e5be81539136054e0a984228687204c1a1c34f0cb1098643782618686098233fc65d0cff19c40e8446d8bc211b233dc0a705610c7632c831d8ebe0c765be831d80860c7233ccaf303a9089e5c982279702089e556822795d6089e5768227868a089e4e48227943e089e515822786fe089e579822686f3226c2fd407387e2)))) (q (q (ReplayFast.packedGroup 6 0x5d644b81748ee7207438a46d190361e4a2f3c60f0bcd155602685548d8318143604631904e18c22bbca5f0aed137e3688b7e84c7098c5be417d84ca0b6a0bac17d02eb05d426fcb7d09bf18ac26fc67f09bd1dc652e8b2a844b3c1c112cf09044b0894781436d87ea0db61fb836c8edb10443b6c41b0be91c9642b85188307060c57641818c2206060c0860c8e272df4389c66f0e1b182421146f78b9e1bde5f485d48dd72e14375c7a90dcb205c17746a38c56185a250c32b094312845c646898b461a262348b328d0b2e14342c8510c7918965b686248c9328d4324c82515c9161619b85848c4b0fc4312cb8b0c4b0fd4312c3f70c4b1894324ca3515c91896412850a8c0f11a4598458588d2161659e85188a572e14295c6e90a57209c17745199726146617982fc8a032e34280c99d0ded12ae1c28b8c8947389c251c2231c510f765c983dd827e0f7612183dc893f1b945bf40a38212028e0518112893b2e0424ec2510ee10f76179824681230424048c113012302441eec0a30f8d061e19b81878b0a2baa04ac6e9012b02540c3c6eb030f1b740c3ca6b030f056c5c640958eda025660e8095830e025604a83dd8f3e0f721f3cab103a10f7625183dd96de0f761238248844b3c04112c717080502563748095812a08965c982258eda089636e822596fe089660e82258dd608965b7822587ba08961cb8225971a08961f382258346089638982258e220896112849d96fa12762c5849d819a1276214849d88021eea1f3cc1d07cf1db41f3cb6f0e290f765c983dd96de0f7638a83dd8e220f9a0c3c76d030f1b740c3cc1d030f1bac0c3c873030d0c1e1ee830789c60c1e239830788ee0c1e21a830682b72dfc0adc42102b50b8e02c8772830f2dbc0c3cb7f030f10a40c3c4db030f2df40c3c49d047d056e5bf815b80fa146204ac79f012905565c08155955a055628084b0812b2dbc04ac09502ab2ccc0aacaf302ab2cac0aac6e902ab1b740aacb7f02ab10a40aac7cf02ab1db40aac97102ab30740aac6eb02ab0b8c0aacb8d02ab05540adc4ab02b7136c5be4155934a05565798155830e0556234815596de055636e815596fe0556214815592e2055660e815589460556295815595e2055632581559706055636e8155983a0556375815596de055625b8155893e05563c781558f9a05560aa815b82b6181e0b0860789b6181e16d86078d0a181e3a18607867e1892295cb3d0a57092412342e396fe0b8e5b782e388520b8e1cb82e289571c34255c725095714ac35140958eda02564b880958dd2025636e809596fe025660e80958dd602565b7809594d602563448095971a02562108095812a12ae38684ab89562df204aca6b012b2e3404ac397012b2dfc04ac421012b29bc04ac607012b01ec04a4607971a181e3e9860796fa181e5bf86078c0e192603e864996fe192621d86498c920dda3e9cb7f0fa703343e9c07708751f3e60e87cf96de1f3e42b87cf84821f3e3cf82468d132954344c6890a57192c295476d97161db61f8876c8b6f2cf457542e384220252170c2e305c316dc170cf5305c316ac170c2e10f9f1be478e476d97161db6374876d8dba1db6375876d8eda1f3e5c687ce8fa315842c74687874211d2342c6850d0f1a1c2f947cf94d61f3e5bf87cf96de1f3e21487cf874211ca04ec09d03991f365ef878e8edb2e2c3b6c6e90edb1b743b6cb7f0edb1bac3b640038882000a3e5c15703a912c62588b80800710e4001c5d10007000c0e647c988d20b6a255c4ab16fd19ee054867a8d471a24351c1d50d472bcc599436b971a0dae44d836a8c271a8c30947c7809207323e2c3a10f8b0fc423947c38bea1f0e1dd810a8f830ea423947bb85021eee2a587bb87861eee14587bb870a1eee0bd87bb8f7613523cccb7f0f3310ec3ccc1490f3310b4246433582ae0d02110c0e3044303a4110c0d904430374110cb8d04431ae4110c221066b01dc19ac3350be903e607c8799816e04fa2e3c3930b8f130c29f42cd8b8e0b3679282cd8b5a0b367aa82cd9e420b362d582cd9ea60b3616687999e3a1e6616787999ea21e66097879985ce0b267d382c987b20b2215dc2bb0f311dc62fa82b08e5f094c397cb930e5f1584397c72f0ee302dc07c45bf9bae16fe3b88dd48b6f3d542dbc2cd0b6f16fc2db47358a96073219cc73506730ce43e0c3b70f711efe02187bf8c121efe5c587bf87e21c8e39181088e73255439cc96103a11cd62078735886a11da19cc1cd06730edc19cc41908e50cae19c832b86562df22dbcfa50b6d150601f85408c93228c32444898e6a122639c848989120d3a1ebcfe307af0f5c10747bd97021ef63d6862487cf2dfc1f3c42907cf2dfc1f3c47307cf11dc1f3c09507cf0f9c3dec4c10f7b12543dec1450f7b01643dec21505151eee02c81448f4b01d43d2cb7d0f4b1c642de44d38186134e33284d386e2134e26987a58f4a05221eec3dd0f7310f423a47b3892a11d23d5c34f0ec11e9e210843a8f4b1074246479d8a8a2caa38aca350e2b25c457243d39706077e42881df90ae077e5c081df8ac22e4a0bdc3c302f726ac59540f18cc62dfa034c06901e1012e2a983d2807705ec01dcb8b00770fc401dc3a1007711cc01dc4750077104401dc41b00771e9401dc04b007700ec0efc79d03bf077c38ac10f0e2b) (q (ReplayFast.packedGroup 6 0x14e2a8805380a601c65c5807180e207be5f481ef88c607be2b481ef856a07be26581ef831607be1fd81ef8bea07be0f781f787fe07de2fc81f78d3a07de5be81f78e3207de33081f78fb607de27881f78f6e07de1888b8283df206c26c418d87420636208847c83170e840c5c4d9031725b40c5c3f70317026c0c5c475031716a406dc5c10a7d01c640d8071847a1f5a029cb8100a7206c029c74f00a70fdc029c96900a70cdc029c23d00a70abc029c31500a70ffc2fa403d8b4600f62a2803d903600f613b803d8aa600f613f803d8f8e00f6038803d971600f63a7803d866e00f6556803d807a014e0f780538c92014e4b8805387ee043a01ec545007b01c401ecb8b007b00f4029c3f70c9100f62a2803d903600f6038803d971600f63a7803d8e2a00f6556803d866e00f613f803d8f8e00f6087803d8b4600f613b803d8aa600f601e805380a6036e0c682fc80a7206c3eb403d8a8a00f6556803d972600f655a803d866e00f613f803d8f8e00f6087803d821200f6006803d80e200f65c5803d8b4600f640d803d84ee00f613e803d8aa600f62a8803d8f5a00f6127803d85fa00f614b803d827e00f630b803d80c600f621a803d892a00f6221803d8a2600f62fa803d80a600f606d803d8f7a00f639e803d831600f601e81f796fe07de2128144807b206c01ec649007b097401ec963007b2df401ec06d007b00f40fbcb9503ef07e40fbc1f70c7d093e40d87d68467206c119c2430467190412041ef972607be42881ef85e607be28c818d8c2e115a090cb7f02431094076c14501db185c23c40a387f61b42038c7eb00e31f1c038c5a300e3206c038c27700e3154c038c27f00e301c4051cb7f01471b74051c6e1014719d4051c3a101470fc4051c359014717e4051c04901472df4051c25d01471eb4051c4570fad01c63f880718fd601c62d18071903601c613b80718aa601c62a8807180e2028e43980a390be028e42880a38e86028e5c180a388ae028e24680a3849e0c42038c54500e3206c038c08b00e31f1c038c7eb00e301c4051c6e10fe9022e50f869a80e31fac038c7c700e31514038c27f00e3154c038c7f100e308cc038c7f500e319d4038c81b00e301c4045c96f01172554045c96101170424045c0a30117022c076c7f501db25bc076c18d01db2b1c076c0ed02431d2c090c2470481022e002808b8116048620b81218ade04860e88121824207be3d8863e81db17d4076c62d01db17f4076418d8aaa090a051c81b014707bc051cb83014716e4051ca2b0147155412140718fd601c63e380718a8a01c613f80718aa601c63f88071846601c62d18071903601c62a8807195ca01c657580718fce01c61de8071866e01c603880a39706028e12080a383ca0f72038c33700e319d4038c81b00e31eb4038c5b900e301c4051c417014717d4051c0a3031b0b0c0c6c1e5027d028e3d680a38c4e028e31f80a3831a028e1cf80a38f7a028e3a580a3848e0902038cb9300e30cdc038c67500e30514038c02700e30b4c038c05d00e3185c038c63f00e312a4038c5d500e30484038c07101471444051c65f014508ce40d82338dd208ce1d08233884a08ce3ac8233828a08ce263823384661fde09087f783561fde1de87f797061fde3d687f78b7218fa3f8c5a30fe309dc3f8c81b0fe3090c3f8c7f10fef091c12047f587421fd61f887f5884a11ca3f8c8510fe31d0c16d47eb84821fae40d87eb85de090a3e3c81b09b1185e05d861781521f1a2a7caed0a9f1fb43b244d982da136612184d8862b206c18ac617062b0c542a746d182121b462fc86d1809a1b4602186d18da22df23f0c81b0fc3090c3f047e9887a11e23f3caad0fcf2d9457542fb85f61f9e17987e797021f9e4348b928fcb2e0c3f2cb930fcb16543f1c657027d1f861778240807f00fc08447df8d4a1f7e21087df884a1f7e1c18b8c8fbb05a417b475389961d4e1a087538ea614fa18ac3150fbb05b43eec81b0fbb2d943eec46f0fbb185c3eecb830fbb21a43eec2fb17011f5e18987d784861f5e3a182468fa3255c3e8c95d0fa3256c3e8c4e11715185e0b68617862a18f201dc24100770bbc01dc24700770d8401dc3bf00771d0c01d40f180f603c603e80f181e2185a3dcc3f50fa10ee640783b887bf05ac1efc7d707bf138c1efc3df0f711f661f483c68faf11dc3ebc4730faf0fa424a47d587f6043a3e9c6dd11291f3e1e687cf827e1f3e05385ce8f87297c59947bf811e1efe04487bf80861b8a2e4c0a70b911eee5ba82ee820b0b74082c10508ad1e5e16d8797818e0b7225ec0090d95127e5bf849f897a127e35c849f8856127e05c849e86d32e0c1b4caff06d11e4e2658793898a1e4e26187938eba1e4e5c5879387ea179a2cdc75d0485164e3c985938196164e05a85938bea164e1db810a8a3b164c28ec59b0a391e4e084879382261e4e06c83b6859718c41654045970201162fa80458f86011633a8045808a0ac23c2cb7f0f0b10ec3c2c1490f0b051c3c2c42d0f8d1b8e08986e381461f1a340c0410d031a04371c03f0b9b010c3ae402b8b9a00ae2e7802b8ad200aa068c0b901a100a60148dce82f300a46e6407f80fe1e5a0b6c16d02f32dfc0bcc6e302f305e45c2469d92aa1a7206bc3370f09008606b80208bbb18143df411790be177202dc05b022d) (ReplayFast.packedGroup 6 0xd4407a41d986a20762005c32b0015100e19584028b670a942d9429186560a422cbc32b0b2d09a625182688027004c2e2c4a30b891456251851580261452321c4a31c6118fe1958ee08c4f0a947a840298052379a03fc07f1b69182e0148de88baf128c71945bf894638d22dcc32b1dc516d61958ee48b530a947a94591854a3d522bec07f1b6514de5c98537883a14de29b84e288c32df4230c05708c10bd65c982f5823e0bd229bc49505d513e627c8b8489e302d429b44cf82da133e37484cf8dc6137a0c5c16d0315133612884c7817e0a2a250c9690c91127e242863888ff09440f141cb8aca072e11881cb81d2072e0b681cb8c72072e24281ca88df190c11e443f92d210fa235c0bf08d72e0c235c25108d708f4235c2b108d71274235c29508d702c4235c12502810e76411839c888705b4221c6e9088708c424f42e1854a0b821fec6e107fb2dec44a42e19e460b821fdcb8307f7096c198cb830663047c22b41bb82f206ee27184cc82f310f426740138052004e1fd801382f2004e5c18013802606ee2df8dee82f300a40bcc64707f500a603f8029805205e66d98179866205e65c0817982f206ee0dd8dbc866301fc198c029066313946d9432b89420cae5c5832b86560cc61988b8c87f7379c1fe407f80fe0d466b7835182da35b2198c35106630cc45be401f803e074a1eecb7f07bb02f4235416382c62e5a1e2c3d70a1d0ef64d583bd8d1a1bf21cfcafd165d0dce5be83738e321c4a191c5f70f550c5677d83159e1e0c5678883159e020c5638b8ef485eb049417ac49505eb0734175c55f05f90b4e51982d38f420b4e388832285971ca437942c39136061215ac1af03a90a967a782a587523d32150c0a9039908be11780a2853b0a3414ec031051509662078259886a11fa127c80b049f1b6c127c659049f068c127c71f049f1c64127c34f049f0f0c0d742338a8a2caa0fcc5e70db507de24a85ce83df09643a341cf8f52073e4058894837f203c3f341b787d606de21585b4835f2cac0d7c1b716610636598818d98622cca039c16b00e504b641282ca82432dd459540fd8afa03f6150810e806300c407ecb850481038e4b68ae481ab05b406ac68f01ab010c3a840a39702028e15a80a397d20aba030c04908ad014e5c9805381aa014e2c8813e80632dbc018403d87e217e201dcb81007708f401dc1af007706fc3b240318a8a00c640d8031806200ee3cd803b8c9200ee01e803b903600ee01d8242807b151401ec031007b206c01ec053007b2bac01ec337007b00f4030c5a300c309dc030c55300c309fc030cb7f00c30184051c2b101470904051c2430147091c051c425014710ec051c145014707f4051c61701470b6c051c85705f9018640d87d680a7206c26c403180c200c6029803184fe00c601880a392d2028e4ee80a39716028e05180e382ee1baa018c06100631514018c3fb0063014c018c03d00632e04018c5a30063206c018c2770063154c018c27f00631544018c7a90063119c018ca31006301c4018caed0063043c018c109006317d4018c04300630ffc018cb93006300c4071ca3101c71ea4071cb8101c7206c071c23d01c7073c071c53d01c71d7c071c71b01ad01c60b6807182ee0bba030c03d00c32e04030c55300c30184038c5f500e303f4038c41106e501862a28061903601860298061807a018613b806180c201c623382b080c3206c3eb405380a6018640d806184fe018626c806183161f82029c81b00a7014c3eb40318bea00c62088031862a00c61fd8031821200c6071803181b200c6030803186b200c60188071871e01c623c80718c2e01c603881219706048616a812185ea04860f58b9480a7014c090cb93024300f4090c5a302431514090c81b024309dc090c553024309fc090c1ef02430cdc090c74f02432e2c090cb81024317d4090c121025b25b4096c0fd031904865c08121824204b62fa812d87f604b640d812d831a04b6127812c831b10443e24121970204862fa812187f6048640d812182da0486090812d800a04b65c1812d88ae04b630b812d825a0636092818d831a07de5bf81f792aa07da0f7c27703df00f40f7c23d03df014c0f7cb9303df2e040f7c5a303df154c0f7c07103df2e0c0f7c45703df185c0f7c3fb03df17d40f7c29503df00140f7c12d03df02cc0f7cb7f03df07bc0fcc47903f325540fbc3c50c1507be40d84d8824305dc237407190ae08ca029c03d00a72e04029c5a300a7206c029c27700a7154c029c27f00a71544029c05300e301c4090c1ef02430a74090c1f7024304840fcc3fb03f317d40fcc1f9054b0ffc127c969049f1a74127cb8b049f1edc127c5f9049f2df4127c719049f19843ed41f9903607e60b681f9886a07e60bb81f98e4a18f2090c29d0243206c090c12109b107de16d81f788ae07de03481f78c2e175a090c97102432e2c090c96d02430e84090c96702430fdc090c95b02431d64090c09b024304840fbc35903ef1a940fbc6dd03ef19940fbc04903ef0acc22b41ef970207be40d81ef856207be18a81ef85d6062e34987d480e3014c038c03d00e32e04038c54500e3206c038c27f00e30cdc038c2a500e3118c038c74f00e3132c038cb8b00e3062c038c67509b1014e01e80539702014e2d180538a8a014e40d805384ee014e2a9805384fe))) (q (ReplayFast.packedGroup 6 0xe02041c4eb010507ae0f58b8288c319945c2414182822dfa165ca59059500e601c8460868f1bdc5c941b780721efa060c0c1036d0d162418b7e85c70edc35842a793561dc214ac56b1705089e12382278fba089e0b38227890a0b8a0a6cb93029b2e040a6c85f029b20940a6c227029b053431c40f784a203de24280f790ae03de16c80f785b603de0df80f788de03de07b831081a7258406941bf890a06fe08b81bf852a0ac20a6caad029b20940a6c1bf029b2bb40a6c345029b1d2c0a6416790a2091a0afc7ef02bf15a40afc76702bf010c0afc10902bf04340afc16702bf057c153c2a7068f0d1c25647299c821ca66e287288e7b2bd439e4347868e08e23a3c38b172911ae5c1846b84a211aa3a1ca270e871c7c3ae44bd834612f60cf84bd88a212f65be84bd944e12f630284bc84cf1c24133c5e104cd097e12f82e88a0b1cc41ce41d38a0a074a39ec99116690e064b383808e73289c00443159e1e0c5618a8f028df305b437cc1690c7112265c6848989121962377c07d0f4d16d624c81e28963088c258c499096116b60d185ad832a1d822c8c19f0b23033414043f38b5a1642103c2070b690af610f826a804b0fcc012c025057916be07486ee800316bc000c0010df31be4792446d88da2df21d8c3b117091ca66ef826c884f2e14213c6e9084f206421343b190160ec2393cb850e4f20141d8471794562bb2389c3ef0bf1144e28981488d9f153c5c046298dc218a64d086298c521b3a361c6a50d8502565c2809590460252197c195065d1bce52986f394c60752235c49d08d71e5c235c20108d51b8e5c286e38f3e091a368c79f0fb907ae09181eb83d60b7234eca350d3b25a4578469b8aaa1a6e33a869b82121a6e1f585f48b3f06841c44575834215d62a88280834b2df40d2c8e7034b23a40d2c907034b15d42f74083834a020a2b5cb810ad709442b5c2f90ad711fc2b5c2b10ad708f42b5c6690ad7152c2b5c2950ad7167c2b545178622145e28b81d28b3b28ac2ceca630e4d0b360af82cc8a2f167416d44898912129204ec4df013b047c04e40ab8fba02ae1cd80ab868202ae36281ae813b2e2c04ec3bb013b0e4c04ec111013b0d7404ec517013b02ac04e468d80ea1a360a4868d858e12ca03bca5d00ef194c03bcb8d00ef1d9403bc65900ef1d7c03bc1a300ef2df403bc04300ef01dc3b7468b8b722caa130c26110d50e964aa83a58e720e961d2868b95fe2cc20a3c213028f051c17e401980820062063c66d018f0bf4063c0c70d1702c40a2466d815e19b605d81448cd31df45c042e397020b8e26f82e388760b8e17186698d7219a62158669882a19a61f186b08ccb091c332cc1d0c75196e52e865b8aee196e5c6865b858e137a15dc6f105771b143ce42a985520aea2d5c80f0b5519562428456888f2974223464f89322e4a280cb8d0a0329ac2804643888e2e3231fc04d0c7f010c31fca310c7f19545c54627970a189e40d82ee8b8b2e142e2c81b048d16e635285b9933a16e621d85b980fa2e322d5caad0e9d0b0e5c682c38cc20b0a289c3e30a270fb424640d3874a034e28981d080a7034c02940a384aa028a200c4130801064603a81908b5316ac2d4421f83b2087a29bca210a6f124c3ae417d82fa2e0a0b7c16d0a6d015e334805796fa015e02b816f971a05be03b816f983205be332816f818605be2dc816f82de1e9a2dccb7d0b732e342dcc0770b732e142dccb6f0b732e142dcc4d90a6f108421d4095812a2e12175cb9305d71654175451395ea2cc2269cb8509a71ba421343cb89a62e121b8cb8506e32d7c1e542258c2e0ac20c8c191044b079425942038406089631f82259dee0892170c6450a7d0a460b587f4844b0a44112cf0d044b0894170cf2705c30004170405780ae0dc6212837182d60dc2167c2cf0c4d13de57f864e878b0f1427a4205840a16e2269c6e90f7502563cf8095970a02565b78095812a0bba251c5250b9d111e4ce812084db09b4321432b8366184208dcb5f02372bdc0c640578482015e5c280578656015e02b811b96de046e0c6811b88d2046e5c2811b96de046e334811b96fa046e60c811b8cca046e061811b8486046e3eb811b89b2046e177811b848e046e345811b968a046e575811b866e046e2c2811b80ea046e1b8811b8612046e21e811b8282046e27b811b89c6046e38a811b88c22e2a02bcb8500af2dbc02b405b8236016a1a8c13f06a315740e942ab840618fa02bc32b00af306402bcb8500af199402bc66900af030c02bc18d00af11a402bc35100af2bdc02bc24300af1f5c02bc4d900af0bbc02bc24700af1ba402bc1df00af214402bc30900af0bf402bc52500af111c02bc30700af144c02bc51100af2df402bc07500af091402bc4f700af050402bc05705570474155c2ab09471d5c011435197060d461a884a3831a128e23484a39832128e5c284a38cd2128e5be84a38cca128e06184a380ea128e0a084a3823e128e3eb84a389b2128e29b837086a306341a8c65b06a319b41a8caf506a305ac1a8c1d106a307c42694141829205065ea814086572e14195cb9306572d7c195cc19065719b4195c65b06570634195caf706572bd4195cb8306570744195c1f10657136426942cd82320522112c32b04490aee1a882ba854b0a941664051894601461a8805081eb) (q (ReplayFast.packedGroup 6 0xb1e1a782c787360b1e08882c786b60b1e1ae82c7865a0d7a141cb8b05070e8429f42138af6084e5c58213817e084e16682138292084e2598213823e084e1688213858e084e1dd82138952084e14b82138506084e04282138a4a084e06f872a835306840d4c0bf035301d40d4c1a904270104109c149042712cc109c5570427047c109c2d104270734109c3bb042712a4100c0a90221048e00781239016048e5758123866e048e57281238942048e17c812382da048e3748123817e048e36281239726048e7fc8123a006048e172812389ea048e287812387ae048e120812386c2048e0af81239ca2048e6de81238402048e37181238996048e5c58123817e048e5c9812397c6048e12281238472048e5c181238602048e17f81238746048e0c781238416048e36981238876048e0a48123823e048e09281238246084e1dd82138cbe084e1098b9487472e0c1d1c0bf07472e4c1d1c2ff07473c0c1d1c24107473ac41d1ce7b074738e41d1c4e5074707741d1c6470747378c1d1c1270747146c1d1cd4507470aa41d1cdaf074737141d1cddf074709c41d1ce45074714b41d1c2b7074708141d1cdef074709b41d1ce410747149c1d1c59907470aac1d1cef707473c2c1d1c27b074739241d1c57307470afc1d1c20707473bec1d1cf0f07472e2c1d1c013074716341d1c00b074716841d1cbe3074709141d1c239074715ec1d1c34907473bc41d1cf0707470b041d1c07d07472e341d1cf2d07470a941d1c24b07470e843a94303833e0c0e03a82c1858212ca180c4cb060302fc180c6c506032e4c180cb8306031f8c180c46906032cd4180c301060701f4181c393060716cc181c7330a7d0c065c6830194a60c061d087528403121410042f984821e2a179cb8d05e72e2c179cb3505e71294179c5fb05e7071c179c8ab05e70d3c179c1d505e70e6c1ad421380420442100cb3104032bac100c46904030cdc3f1415f82be080600782019016080612182018482059a0afc00f02bf202c0afcb8302bf09440afc24302bf09040afc36102bf08040afc0bf02bf13340afc47f02bf19340afc1a302bf06840afc20b02bf12840afcb8b02bf084c0afc3f702bf057c179c6f905e719cc0f5c14903d718dc21d415f9016057e242815f90be057e2a7815f83d6057e5c9815f8996057e1e6815f82be145a109c80b04272bac109c7f3048d080640582018dd2080631c82018fe615e2007c00f0485074e28181d3972a074e28681d2823b2e0c08ecb93023b0be43f1400f817e003a07bc3110965006600c8b7c801f2e04007c559001f0e8c007c64d001f0804007c07d001f16fc007c0f7001f110c007c6c5001f08c4007cb31001f0904007c469001f2bdc007cb93001f1584007c3cd001f04fc007c347001f0c0c007c301001f0bcc007c63b001f1b84007c4df001f10ec007c213001f10ac007c6b9001f133c007c4c7001f1ac4007c5f5001f0164007c491001f0474007c587001f0abc007c57d001f003c345c2450e8d110e0b6844382d21e2a07bc55901ef080407bc07d01ef2e0407bc3a301ef2e0c07bc29501ef110c07bc47f01ef2e4c07bc54b01ef05ac07bc6c501ef090407bc0f70c7508065c082018ab208061d182018c9a08065c68201933a0806100868b82361a2e598868b84821a2e5c9868b88d21a2e2b0868b827e1a2e179868b904a091a263c4c70d170a04345c2550e690e8e0d083a38a920a02100c16b04032e34100c99d04032e04100c55904032e0c100c25104030e8c100c28704030684100c54b04030904100c68b040308c4100c29504031234100cb93040303dc100cb31040318ec100c46904031b84100c2d5040308040a4460b9706182e5c0860b84a2182e143860b8a96182e118860b891a182e1d1860b867e182a345c823079503de5c080f78c0e03da14acb81052b158414a465b891a182e5c0860b9706182e128860b85ba07ea2ebcb810baf15fc2ebc59d0f0516fe1cc82408ab305ac2acc8250ab32e042acc4a10ab32e2c2acc5590b7f01f42dfc2410b7f0d842dfc52b0b7f137c2dfc43b0b7f02cc2dfc42b0b7f17d433a4559894215665c5855982d615664128559970215665c685598b7e156632685598cea15662eb8559834215663058559823615665c98559831a15661208559879a1566234855986c215661238559868e15662428559841615661098559827e156621d85598bea156614c855981321562305c2410c171284305cb810c172094305c16b0c172e34305c5bf0c171934305cb8b0c1719d4305c5d70c172e0c305c47f0c170364305c6730c170d84305c4e309cd175e26385d7899a175e14085d78532175e14785d79706175e08d85d7831a175e12085d788d2175e1b085d7827e175e06385d78aae17d22dfc399048116ce25985b3829216ce0f285b385a204fa2bec53f041906960d286f28a131b8432d42e78b660b9a13dc60b04f500a6014850880ff01fc6e541dd8afa37220ecc1d903b909ee13d85be8a1314242df427184e2175a26ec4dd0bad19ae3458b7e8b7326842dc41a5922a0692332c68d16fd196e32d8b7e88871b8422145178a2e2e0a015c02b17250e9661983a482df1b740b7456b8f9e2e4a010c00d0041059e0b38b848ad31bbc5bf43b987722e12256c16d0e250b361668b7e89071b945c243818cd6) (ReplayFast.packedGroup 6 0x1be30b806f8d7201be263806f836e01be12a822e80cb01f4032c00b00cb2e04032c31b00cb1a24032c23300cb2bdc032c9a100cb2e4c032c56100cb0194037c39900df02fc037c825044d01965c08065972601962b080659342019635280658a9601961898065862e0196224806588760196186806584e6089201dc2430077002c01dc5df0077202c01dc8510077091c120400b801600ee41285de80271b8431d400b8026002e005803b970600ee05f803b8bbe00ee01d8065847601961218065832a0196238806585de01960b685088077177c01dc00b00771ea401dc013007702fc01dc5df007700ec032c06500df0f54037c16b061d0196009806580ca01be177824880cb004c032c0bf00cb05b415d403b9462002a019c4f300670c9c017c1a1005f12ec1e740198dce101a009c0bf00272e0c009c01900272e04009c2510027090c009c00b00270a2c009c2870027068c009c0ef0027004c017ca31005f0194017c5df005f2094017c53d005f119c017c765005f2b94017caed005f010c017c3f7005f0354017c10d005f0a6c017c109005f01dc017c361005f00cc017c03b005f08f4017c0d7005f07ec017c19f005f0834017c20b005f11ac017c105005f01bc017ca59005f1864017c797005f2df4017c099005f229c01740659052038a009c01300cb20942ef40138bbe004e5c180138032004e5c0801384a2004e14380138a96004e145801381de004e12180138016004e0fd8013833e004e5be80138156004e14a80139726004e00980658d8201960b6806582d2019603b80658396170a009c1a300272e0c009cb8100270944009c24300270194009c7d7002502ae5c180ab970202ae12880ab8dd202ae25e80ab802601de16f849e80cb1d74032c7390d95006605f801984860066005801980320196518806590260196032807780ee02ae5c5843e80cb05ac032c5df00cb1b14090401984860066005801980ca00662ef801990160066055801994ba00663298019949e00665c6801980fa006600c812389b2048e021812387ea042200cc6cd00331d7c00cc1a3003328cc00cc6e700332e2c00cc709003102ae2ef80ab901602ae26c80ab8bbe02ae362812080cb090c032c81100cb09041e540258b6e091a009cb810027004c11e400b847e002e00585de80272e0c009c5650027158c009c48d00270414009c06505b9002e000800b8016004e5c180138486004e0098025801e009601280ab90be02ae40580ab8c720902012c96d004b2b7c012c96f004b004c012c243004b003c012c80b004b05ac012cb93004b02fc012c09d004b0094055c1ef0157043c055c10901570904055c043015718e4055c75d01570bec055c1a301570a04055c70b0157152c055c57f01571694055c0f90541004e00780138486004e4b480139716004e4b68013895a004e5be8013817e004e06a8013939e004e56f824e8017090c005c0130017002c055c00f0157202c055c85f1129004e00580138002004e5c18013817e004e0f780138486004e3748013817e004e012801382da004e3628013801e004e55680139016004e57880138d3a004e00980ab971602ae57980ab966a02ae22580ab86ae02ae52980aa8017002c12140ab8b8e2e3204ec1ef013b0f34012c1a1004b1524140400b8002002e007800b9016002e5c1800b801600960b680258dd2009605f80258d8a00960d7802596620096120802588d20096123802585f60096009802595e2009619b80258fda00963f180258cb200960d080258a9200963ba8b7c802705b4009c80b002728d4009ca2b00270d04009cb8b00270d3c009c3ef0d69002e3c5824080030004005c2430017003c005c80b0017059c1204001848600060078001848200061d8800185f200064ee8001894200065c58001801e000640580018116000617c80018dd2000605f800182da00065c980019ff20006801800185ca000627a80018a1e00061eb8001848200061b0800197c600065c1800182be000672880019b7a0006575800195ca000619b800189960006091800183420006000800b8dc6002e108800b8fae002e1c2800b8fda002e0a3800b971a002e055800b813a172a000c1a1000328ac000c4cb000339ec000ce3900031394000c1dd00032e0c000c6470003378c000c27b00033924000c57300030afc000c24100033ac4000c2070003004c000c58d0003002c000c1270003146c000c36100033514000c2a9000336bc000cdc50003377c000c27100033914000c52d00030adc000c20500033bec000c5a100033c0c000cf0f00030004012cb8b004b02fc012c16d004b2e4c012c245004b08e4012cdef004b15ec012c26d004b3904012c527004b1664012c2ab004b3bdc012cf0b004b3c9c012c1a9004b0bfc012c303004b0b04012c349004b01f4012cef1004b2e34012cf2d004b3c1c012c3f3004b3c8c012c2a5004b16a4012c24b004b0d04012c263004b0094097c21f025f09ac097c269025f0a8c097c1f5025f100c097c405025f0b3c097c12f04270b2417341a9834206a619b81a9971606a60b681a9817e06a636281a9848206a61b081a997c606a611c81a9970606a606381a98352084e5be821384260a0e03d828380fa0a0e0fe8283971a0a0e264828387760a0e14182c78a4a0b1e4f082c785e60b1e52982c78de6))))) (q (q (q (ReplayFast.packedGroup 6 0x49e01e81278f8a049e1d0812787e2049e5be81278d4a049e2098127883a049e2ce81278bba049e1ac81278bea049e38581278bfa049e5c081278346049e045812790be049e3b3812782aa049e1a781278de6049e5798b3482472094091c16b024728d4091c5ab02470db4091cb810247124c091c4cd0247068c3ae410d821a048e11f81238002048e0b58123817e048e09181279716049e33a8127807a049e3e281278742049e1f8812796fa049e2098127883a049e1ef81278bba049e2fa81278e16049e5c081278346049e39b81278e5a1b6a091c23f02470484091cb8d02472094091c001024705ac091c0bf024728d4091c64902471d3c091c77b02470fdc091c3370247043c091c49302471004091c31d02471d74091c1b50247068c091c6f30247048c093cb81024f1fb4093c2410c81048e05f81238516048e32681238bea048e1478123899a048e2ab81239706048e1e681238236048e344830882430004090c16b02431084090c75b02431f1408cc64917150436412810d82d6043605f810d9462043622f810d95ca0436000810d82d6043605f810d87ee0436084810d8086043608681198f2a04660d181198e160466299811988e6045e20e8358821b05ac086c0bf021b0fdc086c10903ad04160dd8b9281f3046c07cc73d01f312dc5c140e387be2e4a056c037172902a65c080a98332188a000cb6d000100ee4058b808057077c230401d89320076242801d97020076326801d822e0076158801d803a074a000c24300030004015c241073100060b58001800200ae5c282408003090c000c02b0003000401dc5b5007700ec054cc270153091c12040018056000601d8001800202a605680a881af068c14040ad984e02b605f80ad848202b605680d786c2035e21d80d78502082a056c485015b0904056c4ef015b2e4c056ca35015b2e2c056ca31015b309c056c4cb015b02fc056c417015b10b4056c0ab015b2e04056c365015b2144056c3fb015b2e0c056c657015b0d84056c3bb015b0734056c6c9015b01bc056c56b015b0444056c1a1015b0f3c056c353015b14fc056c239015b1444056c65f015b0464056c44f02b902a612080a9807602a6613824681430284054c0a905f900ae000802b8aa600ae01d802b946a00ae5c5802b984e00ae05f802b815a00ae242802b848200ae01580d790ae035e42f80d79706035e5c080d7899a035e339865a80571214015c55300571544015c0bf005700ac06bcb8101af0d9406bc85101af2e0c06bc65701af0fec06bc36101af15bc06b402b972600ae2a9802b8aa200ae326802b8cea00ae1e6802b8056038e2fa80e386c219b206bc56b039902b612080ad807602b66138246815702fc055c7410ce900ee0b5803a8147126409f4077970601de24280778a8a01de2a880778aa601de5768077866e01de3f2807790be01de24c8077970201de0df80778a3a127201dc241007700ec121406f815201be0568518807701bc01dcb85007700ec03bc0bf00ef08fc03bc00100ef13bc03bc07701472e04051c0a30157038c055c0ab01af16c406bc36501af1b1406bc36101af136c06bc0d716f902ae07180ab814602ae03b80ab970202ae00080ab80de02ae5c280ab807602ae05f80ab847e02ae2a280ab8aa202ae57680ab866e02ae55680ab82ce02ae3f280ab890a02ae36280ab86c202ae31c80ab89b602ae36c80ab8dda02ae4eb80ab81562df2071c4250001035e5c280d78c72035e36c80d78dda035e4eb80ab8cb202ae39880ab8e7602ae5c680ab8b3a02ae3798488814701dc051cb8101470004051c4ef014700ec051c5710147028c055c4f90b61028e01d80a38002028e05f80a3847e028e20b80a3885a028e2b880a38ada028e14380a38eee028e0d185cc80ef000403bc03b00ef02fc03bc23f00ef193403bc57500ef01dc051c3f701470424051c10f0147010c051c0e901471d74051c1a301470a2c051c4cd014713b4051c29901470a3c051cb8301470dc407c4077800201de05f80778aea01de326807780de01de5c68077807601de11f80778ae201de2b6807788fe01de2c880778d4201de0f18077834601de5c1807796fa01de3ae80778e7e01de2058077808601de14c8077851e01de1498077877601de1b880f880df090c037c03b00df0004037c0bf00df0d841a2403b904a00ee5c2824080271d145c0400f9702003e06c80a28017203c0b34001847e000600580018076000641280018002003e0b6800f8026003e17b800f8d0a003e3d4800e802705a4000c013000300ec000c8250003002c000c24100030004037c7a900df059c037c39900df0d84037cb8100df02fc037c6c500df2cac037ca5d00df2e34037c07d00df137c037c43b00df02cc037c42b00df17d422f4065878a2e4a01dcb850481004e01d80138bbe004e00780138026019605f8065850201960d18065826201965be806582d6019605f80658d821e52009c0bf0027004c032c16b0d89004e59880138076004e5c080138016004e57b80139726004e2b0801388d2004e2ef8013801e004e3d48013888e004e5c6801380ca004e12080138732004e05f80138c9a004e52c8013949e004e03e80138a96004e2a48013951e004e29480138886004e09f8013868e004e1188013890a004e009806f89be01be21d806f8cda) (q (ReplayFast.packedGroup 6 0xe3aa8003971a000e001801d94d60076204801d8fbe00761c1801d88f200764d2801d817e007621d801d828a007600e8059842a0a2a00ecb6f003b03e400ec05901e5000e0008003812a000e2c580038eaa000e5c6800381da000e5b780038b12000e2a580038a92000e2bf800380d2000e13c8003820a000e0cf800396fa000e04e80038702000e239800388ea000e2be80038e6e000e5c980038236000e001801d97060076214801d820a00760cf801d96fa00760ca801d813a00762be801d8e6e00765c9801d831e007610d801d8b3a0076302801d83460076413801d96de0076120801d94a60076121801d848a0076105801d88a200761d6801d8ece00760a0801d95920076364801d869e007602f801d803a18d2034c00100d30254034c58b00d31d54034cb8d00d303b4034cb6f00d31624034c54900d315fc034c06b00d3030c034c0b900d30334034c27300d32df4034c38100d31814034c59d00d301a4077c12101df2e0c077c09d01df11cc077c30701df1a94077c13b01df138c077cb9301df2cd4077c0f701df07c4077c73d01df2bcc077c1f301df0744077c26703a902761d4809d87420276322809d8bb202764b88b8a80d30004034c75500d32e34034c0cd00d32df4034c59d00d302e4034cb6f00d30d5c034ca5d00d308fc034c12300d311cc034c47500d300d4034c30700d314fc034c13b00d3138c034cb9300d30f94034c4b300d31104034c069013b0abc04ec85f020101ae000806b812a01ae2c5806b96de01ae145806b813a01ae03580ef88e603be3528b2a80d70a2c035c09d00d70004035c09500d7162c035c75500d72e34035c0ed00d72dbc035c54b00d71524035c57f00d70ea4035c3a100d71914035cb8b00d725c4035c60f00d70e54035c60d00d72df4035c89700d701d4035c0f900d712cc035cb9300d703bc035c06b07990276000809d812a02762c5809d8eaa02765c6809d81da0276413809d96de02762c4809d86ae0276120809d94ba0276529809d94c6027611f809d8246027629f809d824e02765c1809d813a04be5c981078932041a093c243024f059c093c18d024f1f5c093c77f1701048e413812396de048e1d481238742048e32281239716048e4b881238c1e048e57881238c2a048e0d981238486048e0a886f281df0a2c077c12301df03bc093c059024f05ec0a24105834604160ca8105833e04163188b7c81db2dbc076c09501db162c076c54b01db0004076c0bf01db05ac076c10f01db0424076c04301db1e1c076cb8d01db03b4082c127020b04bc082c105026710a42394105800204160b581058f0e04165c6810596de041605f8105833e04165be8105834604161d481058742041632281058bb204165c5810592ae041644d8105820a04ce361879c825f0004097c16b025f1e1c097cb8d025f067c097cb7d025f1674097c58b025f02fc097c109025f010c097c195025f068c097c825025f043c097c54b025f294c097c12f02670d64099c24302670364099c67d0ecd04be0b5812f8b1604be05f812f821204be021812f832a04be0d1812f904a04be322812f8eba090a076c00101db29ac076c40901db10a407641278002049e04a81278b16049e0b58127817e049e08781278a96049e385812786b2049e32281278516049e41281278212049e00681278086049e5b781278a92049e2bf8127824e04be0978133824204ce5c1813384a204ce2bd8133800204ce0b5813386b204ce1d38133871e04ce5b78133847204ce2928133972a04ce091813381c212c2097c001025f05ac097c787025f2e34097c825025f2dbc097c241025f294c097ca63025f090c097c16b025f02fc097c75f025f0d3c097cb81025f182c097c231025f131c097c28f025f0dc43974127812a049e2c5812782d6049e05f81278212075a091c00102472e4c091c0ef0247100426a41218a96048600081218852048618d812188f2048657b80f2812b02545f14117866e045e59e813e821b0004086c16b021b02fc086c675021b0e84086c7c5021b0fc4086c055022d041609e818481df1a94077c45501df2cd4077c4690ba9025604a824281370fdc5724095812a026e5b7809b970a090204ac09501372e14120409582d6025608680958136025604a8240813702fc04dc10d0137048404dc09b01df0004077c82701df1c54077cb8b01df0e84077c10501df03bc091c4510247067c091c4cb024715f4091c2410247082c091c73702470eb4091cb930247056c091c4e702470524091c11b02471074091cb83024708d4091c4a702471234091c55b024711d4091c0a5024704cc12f41058242041611f8105904e041638a8105971604161d0810585160416082812396fa048e1208123875a048e09181278cca2e0a082c121020b209c082c715020b2e2c082c3a1020b1814082c381020b1674082c127020b2e0c082c105025f0944097ca53025f2e04097c6ff025f14141a041278482048e00081238236048e0b381239726048e5c0812384aa06ea04dc827013728c404dca5d01372b9404dc09b02471a94595410580020412090c1211719041612d810581f20412086c10d02472dbc285410d8bbe0436090810d971a0436412810d800204360b5810d817e043611f810d821a048e5c981238236048e5c181238246049e5c581278cea) (ReplayFast.packedGroup 6 0x4c6000813180f604c603a81318f4a04c61618b7c812b01d404acb7d012b01ec04ac6c50d4d017650e832a808b055c04a4039848200e601c8045808a017602e8131971604c61f8812f874211ca02ec24300bb016402ecb8500bb0174097c3f70c9101765c2805d8002017602c805d8b8a0176242805d903601763a7805d80720176022805d88e60172049cb3d0611017619b805d8002017602c805d806201763aa805d971a01760c6805d88d2017659e805d8612149201cc24100731a9401cc0450073000401cc031007309dc01cc27d00732e1401ccb6f007306bc01ccb310073090c01ccb8500732dbc01cc0010073206c01cc5c50073024c01ccb8b007300e402ec3f700bb114c02e4039800200e65c2803996de00e6214803986ae00e611f8039874200e62e28039890a00e62348039884200e65c6803994c600e640d8039883a00e6209803988ea00e6097803980ae00e61d68039826600e61988039905e00e63ed8039826200e61e4803983fa00e601c814082671074099c0010267138c099c495026719ec099c727172504c62ee81318e3204c637f81318ece04c619a87da825f19d4097c6b1025f0d64097c10d1701024e242809388d2024e000809396de024e40d8093883a024e3a78093866e024e2c28093967a024e5c98093892a024e0868668808b0904022c12f008b090c022c001008b00c4022cb6d008b1b14022cb85008b206c022cb31008b11a4022c1af008b1894022c627008b0d84022c52b008b1714022c0450127024c098c9dd02630514098c10f02631214098cb8b0263185c098c3af02632bac098c5570263192c098c1e7022d04be000812f96da04be018812f8d8a04be120812f966204be22c812f8486024e5c280939036024e5b680938c4e024e2e2809393ba01762c28aea808b0004022c27d008b00c4022c6c5008b2db4022cb2b008b04bc022cb85008b206c022c357008b06bc022c277008b0d84022c52b008b011402ec14500bb009c02ec67500bb024c02ec55700bb0174098c29302631554098c4cb02630d04098c1e702631b4c098c65f047104be000812f970a04be40d812f8aee04be121812f83fa04be1b0843a808b2db4022c6c5008b0004022cb85008b2cc4022c469008b06bc022c81b008b0d84022c52b008b1714022c485008b04bc022c3f7008b0f84022cbb1008b061c022c025008b0b64022c0c7008b002c022412f800204be270812f8bf204be149812f96fa04be021812f8aaa04be38c812f868204be515812f8ece04be1bd812f845a04be0ab812f847a04be237812f8fb604be19b812f85b204be330812f874a1a52093ca310aa9048e5c681238c5e0de2090c823089904165b987c281f32d7c1d840f38a1e03ca03bca5300ef298c19140039016059a000c0030003000403bc0f900ef01dc082cc2f020b0a445c540ed81da2e4a03bc24300ef05ac03bc24100ef02fc03bc00300ef2e1403bc82500ef041403bcb8100ef01dc090cb6f09f101de0828077970201de5c28077904a01de0018077884a01de277807796de01de00580778b6201de1238076820b2e14082c121020b2094082c123020b2e14082c001020b03e4082c3f7020b000c082c425020b11e4082c105024f0a2c093cb93024f12642e941238346048e0cf812383b61d72090c0bf02432e14090c001024303e4090c3f70243000c090c425024311e4090c12102472e04091c80f02470ecc091cb930247048c093c365024f0434093c495024f154c093c4ef0b61048e5c2812396de091a090c19502432e14090c001024303e4090c3f70243000c090c425024311e4090c4d702430a04090c28b02430414090cb830243154c090c25502432e4c090c85702432d94090c4610243091c090c2e302432b2c090c43901d90436242810d90a20fea07cc0f9021b2e14120409d813a2df207cc0f9021b08fc086c16b021b2dbc086c001021b000c086c425021b11cc086c3f1021b2094086c001021b000c086cb8b021b28d4086c571021b04c4086cb7d021b1774086c0bf021b0a04086c1a3021b1d741214105800204162128105898204161ff81058fd213b2080c24d0b6103e61cb80f9971a03e61d480f996de03e600180f9904a03e61d080f98c8a03e62ec80f98ae203e62c88b7c80cb019417240f38b760b92077c31105a903b657b80ed90ae0dfa05cc53f17c501ae529839e80d32e34034c9ab06d500763e881c08007000c00ecb850481000e0b58003817e000e0358003803a000e4138003800601a6098806996fa01a61408069850e01a603480b9971a02e61c080b9813a02e605c80ed88a2090a05cc10501732dbc05cc4cb017315f405cc73701732e4c07c4069904e01a65b7806980d20902035c01d00d701ac05cc82701732dbc26c406b803a01ae001806b817e01ae5b7806b848201ae1ab806b904e01ae098806b96fa01ae140806b850e01ae034806b971a01ae04e806b94a601ae0358242812b06d4379406b820a01ae0d0806b904e01ae228806b88c201ae3a9864e80d30004034c15b00d3090c1df405996de142a00ec50b003b000c00ec131003b2df400ec32f003b02fc00ec281003b068c00ec287003b209400ec10d003b2e2c00eca35003b182400ec75d0485000e285800382d6000e076800396de000e04a80038b16000e2a580038002))) (q (ReplayFast.packedGroup 6 0x2c039c10d00e71cdc039cb8300e70eec039c1cd00e70714039c0a500e7113c039c65f06b9011635280458d8a1f12013c6a5004f294c013c749035d004e00a801380e6004e01c80138482004e06080138026009e1fb80278136009e3e280278d8a009e1ab802796de009e00080279036009e1218027848a009e11c802786c2009e2e2802789b6009e21d8027804e01165be804580fa01161858045841601165c68045808a034e2d880d38a3a034e27c80d39702034e3a280d38cea034e14680d38d36034e1a680d38642034e12980d389961b4a022ca53008b1c64022c81b008b2dbc022c243008b0fdc022cb31008b11a4022c04501a72e04069c08b01a70d3c069c6010de5011652980458e32011640d804596de01163eb8045808a034e0ad80d3868208da009c0150027026c009c0c100270904009c03900270004009c81b00270ebc009c4cb00272dbc009c1ab00271f14009c6c500270d5c009c24300270914009c23900270d84009c5c50027136c009c43b0027009c009cb7d002701f4009c20b00272e34009c6f30027079c009c0d300272cc4009c013027d034e3e280d38b62034e28e80d389f2034e5c080d38e8a034e33a80d38862034e369832081832dbc060c24101830054060c0010183206c060c6a5018304f4060c3f701830304069c7f501a71d6c069c41d01a7104c069c1af01a72cc4069cb8d01a71ac4069c46901a7298c069cb8101a7022c069c34f01a70754069c3a101a72dbc069c00101a7206c069c24301a71f5c069c00b01a70e6c069c3fb01a70d6408840c1827a030612080c1802a030603980c180720302022cac7008b0cdc022c955008b0fdc022cb6f008b206c022c109008b010c022c761008b0114069c7db01a71984069c3a501a7034c070cb8301c3167c08e40c187ee030604d80c186ae03065b780c18002030640d80c1848603062e280c1818203865c680e194c6038652980e181c2057e055815f885a057e20b815f8b4e057e5c0815f8116057e1a7815f81f2057e086815f83aa057e1cd815f839a039e037811081c30004070c81b01c3090c070c36101c308e4070c24501c32dbc070c7d701c30fdc070c6a501c32cc4070c46901c30554070c23701c3132c070c34101c3056c070cb8101c30534070c34f01c3002c070c7af01c31884070c39b01c32e0c070c11101c31b24070c0e101cf039c0aecb9502bb14443c4415b8e0e056e121815b87ee056e084815b8bf2056e1cd815b96fa056e0ab815b8fb6056e330815b874a056e5c1815b84a2056e328838882ab00040aac24302ab206c0aac3f702ab2b1c0aac555052503065b780c1800203062e280c1903603060608155882a05561c381558276055635881558e321b3a09ecb6f027b090409ec015027b000409ec81b027b2bac09ec13d02ab0fc4071413d800204f640d813d96de04f60d5813d807204f600a813d86ae04f604d813d848204f61d7813d806604f65c6813d8de604f60f3813d827a0556352815596de05560008155848605562e281558026055659881558156055620b81558b4e05565c08155821a0eea009cb6f00270004009c24300271714009c81b00270d84009c7d700270fac009caeb00270cdc009c46900270094009c1170027031c009c08300270eec009cb7d0027043400940338d4a00ce0198155872605562178155835e05565988155848605563a98155804a2e4a09ec001027b206c09ec3af027b2dbc09ec1ab027b090409ec015027b026c09ec357027b00e409ec13b027b2e3409ec6f3027b2dbc09ec001027b206c09ecaeb027b1a9409ec243027b1f5c09ec5c5027b04fc09ecb31027b02ac09ec42d027b105c09ec5a7027b2e0409ec10d027b04f4254413f96de04fe000813f848604fe2e2813f903604fe1b0813f8fae04fe0f3813f95d604fe19b813f875e04fe265813f88d204fe012813f8b0a04fe08b813f818e04fe0d0813f810604fe1e7813f96fa04fe196813f8e8a04fe5c0813f821a04f6398813d839a04f61cd820082771a9409dcb6f0277030409dc03302770e4c09dc42f0277105409dc1af02771ac409dc7530299026e5b7809b8002026e40d809b8276026e518809a80e701cc00a41318d8a017a00acb6f002b2e2c00ac015026304c409ec3f70c9104c65b78131807204c625081318c9204c63aa813192ae04c62148131971a04c63e08131826204f621d813d9356017e595805f966e017e2778023863216c200acb6f002b2e2c00ac01500470fdc324401596de0056120801586ae00560008015903600563a78015847e005625080158eaa00565c6801594c6005652980158eaa00565c68015946a00560008015903600561218015848a005609980158472005607180158876005623c801588e600560a5801586e6005604080158176005602f8015833e005610e8015805a00565ca8015806e00562c98015822200565c08015802a008e1a1802281c72dbc071c00101c7090c071c5c501c71d54071cb8d01c71074071c42501c7104c071c6b101c70634071cb8101c711a4071c09301c72cf4071c10d01c504ee000813b903604ee518813b8f5204ee2aa810881270cdc049cb850127206c049c24301271f5c049c5250127024c2e2413180ea04c627e81308267090c099c001026701d4099c1fd02672df4099c3c90935) (q (ReplayFast.packedGroup 6 0x1a635b806980d2020e13287da803b02fc00ecb83003b1e8c00ec001003b171400ec485003b206c00ec2f7003b10ec00ec145003b15a400ec07b003b01d400ec209003b047c00ec125003b2e3400ecb7d003b0f7c00ec3b7003b0ed400ec3a9003b11e400ec17d003b0b6c00ec495003b1f6c00ec277003b094400ec7d9003b015c00ec661003b2e0400ec12d003b024400ec8ab003b0074041c1850c7d017e000805f96e6017e3d1805f8b8a017e242805f94be017e313805f8932017e02f80698d7601a635e80698f9a01a63e48b3680bf2dcc02fc00100bf1e8c02fc81b00bf171402fc49900bf14d402fc48500bf02fc02fc2f700bf297c02fc43b00bf085402fc20900bf0b6c02fc6890519013e2d78b8080570004015c81700571e8c015cb7300570bc4015c0010057013c015c0bf005700ac02fc71100bf0fd402fc10900bf010c3ca404f809e017e000805f8056017e388805f94be017e3d1805f96e6017e108805f8106017e02f8069887601a61148069934201a62a280698a5e008a02fc0cd00bf2df402fca310241013e015804f87ea013e027805f817e017e084805f8002017e015805f8e22017e0218794809f0004027cb73009f14d4027c473009f0b4c027c3a1171500ae1fa802b800200ae015804f8a82013e05f804f96fa013e35f804f8212013e087804f9716013e027805f80be01a6280806980fa01a603480858876021636b80858a9a18a2034c6a500d310bc240405f9716017e309805f817e017e3d1805f96e6017e29a805f88e6017e23c805f80be01a6177823a80bf2dcc02fc53500bf2e2c02fcb7d00bf297c02fc05f00d30e5c034405f96fa017e000805f9716017e165805f8e42017e52f805f8f46017e5b9805f8876017e0a2805f80f6017e03e805f8c2e017e3c7805f971a017e091805f83d2017e0b9805f8b7a017e44d805f9322017e330805f8bde017e0e8805f82c2017e02f8180805700ac042c4d30491020e3528083884a1202015c00100570fd4015ca5f00571e8c015cb7300571314015c08300571c44015c0010057015c015c7db005708ec015c247005700ac042c82f010b0c6c2c740838002020e38880838482020e000808380ae020e3ed80839706020e5b980838f46020e52f808387ea020e29a8083898a020e23c808385de020e1238083875a020e24280838106021603d80858f9a02160be808588d20216126810481070004041c43b0107020c042c27f01a1020e2098083824a050a039c01300e70fd4039c03900e72e2c039c61300e701cc041c00101072064041c05701072dcc041c23f01071ea4041c60f010728cc041c7a50107178c041ca9701071d7c041c15101071c6c041c1b101070754041c1c301072ccc041c3050c6501ce52e8073971a01ce03e807382de01ce000807396e601ce375824080bf28640ea4039817e00e2022c1df0e4900e60008039903600e65b98039848600e60098039808a00e65c58039945e00e62978039848200e62998039847e00e617780398072017e370805f8a6a1aca022c001008b0fe4022c127052500e609980398a6a10ea019c243006709042954013817e004e0098033970a0902009c03900270004009cb6f0027004c019c033008b011402fc77300bf2e2c02fc00100bf015c02fcb6f00bf04c402fc5db00bf0e8402fc47300bf2f8c02fcb6f00bf206c02fc24300bf090402fc3ad00bf0bbc02fc5c500bf136c02fc66d00bf0f6c02fc10100bf2df402fcb8300bf2ccc02fc71900bf20bc3ed40239656008e0118b36808b090c022cb6f008b004c022c001008b08fc022c773008b2e2c022c033008b0004022c057008b2dbc022c81b008b0904022c52b008b0eb4022c4e9008b0514022c4db008b0e84022cb8d008b2df4022c473008b294c022c719008b129c022c6f5008b1f6c022cb83008b1ed41a0403396de00ce2148033802600ce01c803396de00ce0008033847e00ce3b98033971600ce013803386ae00ce02b8033903600ce1208033806601162438045971a011653180458486011617780458d1e011637f80458682011638380458fb601160ab876680670114019cb6f00670004019c77300672e2c019c0570067206c019c3af00672bac019c03300bf0d0402fc33700bf2e3402fc70700bf090c02fc7d700bf1f6c02fc7b500bf055c02fc39d00bf109402fcb7d00bf063402fc08300bf11a402fc0250fc501165b78534802b010400ac555002b2df400ac341002b071c25240138026005600a804580720116039804587ee0116270804596de011600080459036011612180458fae0116120804597c60116022805f85de017e2e2805f9656017e59b805f80be02162178085815602162168085852202162d38085882e02160aa8085971a02165c0808593ae02160868085846e021607c8085801602160e680858996021651580858cae021603780858ad602160888085834202160418085879e0216021808596fa02164558085886e1c02039cb6f00e70004039c81b00e72bac039c33700e70ebc039c4cb00e7004c039c01500e700e4039c24300e71f5c039c23900e70904039cbe300e71714039c64900e70114039cb2b00e72cdc039c05f00e702ac039c42d00e70a44039c5a700e70094039c58500e7105c039cb8100e70534039c09300e70c24039c08500e7) (ReplayFast.packedGroup 6 0x1d74004c75f00131c6c004c7190013017c004c00900c72df4031cb8300c70ab4031c1df00c7215c031c0e900c70884031c06301272674049c46901271e1459840078046001e121800796ea001e120800785de001e370800789b2001e04a80079702001e2428007817e001e01680078126001e5c180078a26001e21d80078d8a001e0a48007821e001e3a080079662001e092800781d2001e2fa800788d2001e0f58007812e001e2c78007866e001e2b180078532001e34e800785b6001e5c5800783f6001a049c0230127090c049cb7501270904049c2ef01271b84049c4d901272e04049c485012702fc049c02d0127077c049c8570127024c04dc58f0137051c04dc54b0d6102561ab809589e60256277864281270f8c049c3ed0127215c049c1df0127008c049cb7501271f74049c4850127051c049c66903990246242809182120246089809187da02462c080918a2602462fa80919706024642b814680b72e3402dc5e500b714dc02dc09500b71cc4379402d804600b6121802d84820f2a011c001004700b4011cb6f0047016c011c02301230a44048cb8b012305ac048c013012302fc048c2430123206c048c649012328d4048c3f701230424048c0430123075c0e4405b805a016e000805b8046016e148805b9716016e5b78772805b2dbc016405783be0c22016c001005b205c016c16b005b008c016c3f5005b090c016c291005b2e2c016c02d00af08fc02bca3500ad00b6000802d902e00b60b5802d804600b6212802d87ea00b6239802d871e00b61d3802d89de00b6000802d848200b638c802d879200b65be802d848600b611c802d83fa00b61ee802d817a00b60a5802d877e00b602d802d805a0246056810880e7185c08740638a46018e3eb830880bf000402fc1a300bf1c6402fc36f01ed015e249875c8083149c020c2b90083394c020c2690083139415e402396de008e01180418002010640b804182d601063ef80418f8a01065c58041946a010601380418002010651a80418f3e010640b80418bce01060e4823e804f0fdc013c3f5075d008e5b7802382d6008e00980238f0e008e5c680238002008e1fa8023902e008e05f8023831a008e23480238046009e1498027821e009e0218027801a009e1218027847e009e1208027848a009e11c802797c6009e3eb8027804e010621480418826010620e804181c6010653180418bea010604880419702010607c80a0804f05ac013c001004f1f14013c473004f11e4013cb8b004f0e3c013c645004f018c013c02700831d74020cb95008300b41e4402781260002011c001004705ac011c01300470fd4011c78700472e34011c18d0047205c011c243004708fc011c2410047091c011c3bf00471e2c011c6910047026c011c4290047104c011c41d0047009c011ca6300470104011cb810047002c011c0f900470dec011cb830047008c5c940418002010602b80418026010640b8041817e01062fa8041822a010602f80419716010602080738aaa01ce5be8073868201ce38c80738f02180202fc00100bf205c02fc48f00bf28d402fc07300bf017c3af409b88e6026e26d809c8127052c049c145012701d41b94091970202460008091902e02462148091804e02462718091869e02462fe8091821a18b2042c0db08e901ce2348073970601ce0008073834601ce38380738e3201ce38d807396fa01ce066807380ea01ce1c48073896601ce2a480738afe01ce1888073823a01ce0f9867880470004011c819004701cc011cb8d00470634011c4690047068c011c71900472df4011c075004712cc011c1ed00470644011c0cd004701d4011c00100472064011c24300471f5c011c241004703e4011c3bf0047008c0a0407389b21d52011c35100470bd4011c33b00471074011c5470047033c1e3401d8002007640b801d96e60076011801c80732d0c5c940238f521f7200ec01d00472dcc011c00100471bac120401d80460076374801d803a00e2034c0bf0d89017e11682ac804705ac011c02300bf0074009402b8086164a012c469004b16545994007800e0c42011c16b00470fd4011cb73004714d4011c01d004702fc011c12f00e50076000801d8e220076120801d800200763d1801d94be007640d801d96e60076313801d8b8a007600e80238046009600080258d76009635b80258f1e009641587da80470004011cb73004700ac011c81b00471e8c011c2f700470074011c5350047297c011c5c5004702fc011c43b004715a4011c07b004701d4011cb8d00471e3c011cb7d004713dc011c5e900470d8c011c76b004720ac011c83300470dd4011c2ed00471f6c011cb370047285c011c17f00471984011c3e715d900765b9801d8f460076015801d800200762e2801d890a007640d801d85ee0076313801d94be00765c1801d80d2007600e8023887e008e21380239716008e05f80238b72008e3358023966e008e2348023804a008e09380238106008e3cc802380be008a041c09f01cd017e09b805f84120b5a011cb37004711a4011c43b00470824011c21900470b6c011c277004500962e280258c4e0096012805f9682017e4eb805f94622a5a00ec001003b2dcc00ec7a3003b297c00ec02b003b206c00ec627003b171400ec485003b01a400ec535003b017c00ec01d172501a65c180698002)))) (q (q (ReplayFast.packedGroup 6 0x7e1cb801f800e007e5bf801f82da007e1fa86fc803b01cc23c401b890a015a00cc00700332dfc00ccb73054d003677d831480172dbc0054009970600265c980098622002632b8009837200261e681f680030024000cb7f00030074000c17700031ea4000c80b00030024000cb7f00030064000c7d300032144000cb8300030004006c3f5001b183c006cb8b001b1c0c006c605001b2df4006c047001b0084006cb2b001b0d5c006ca5f001b2974006cb8d001b006c006c00d003f0eac00fc329003f12fc00fc4b5003d00863028021833e2df200cc0010033002400ccb7f0033202c00cc7a9003328c400cc3f5003301c400cc01900430c74010c6fd0043194c595401d80020076405801d8f5200761df801d85de00760b6801d8dc20076021801d87ea0076084801d8216007601a80198bce00661d08b8a80031ea4000c80b00030074000c01900032df4000c02100030004011cb7f0047068c011c023004b0314012c3c3004b0094016cb93005b2dcc016c85f005b073c016c7d3005b0ff4016c281005b05b4016c54b005b0fd4016c2a7005b043c016cb8d005b0e5c1ac40198e8600663848018804b0074012c1a3004b1ea4012c80b004b0084012c023004b0004012cb7f004b0f0c012cb73004b0a04012c54b004b0a9c012cb8d004b0094016cb2b005b2684016c0710029009652c80258ca6009600c80258ebe00963848025946600961c38b8a80470004011cb7f0047202c011c7a9004702d4011cb7300470a2c011c25b00472e0c011c8510047073c011c7d3004705b4011c3f50e15008638380218e36006200ec7a9003b202c366401b80f2006e5be801b8dba03c200ac3f5002b125400ac70f0671004e1fb801387ea004e1f881188023010c008c69102110036302800d8c1e00365be800d97160036023822a800f0004003c817000d00260008009902e001e11f80078002001e0118007800e0026004800d80260036388800d817e0036121800d803a00365ba800d89b200363eb800d801a00462508011971600461208011812a00460198011842200460ff801180d200463938011848e00461b08011877200462648011802200560a48015887600565c1801585b60056092801584ee00561dd80158cea005609d8015814200565c680158f320e12009c02300272dd4009c4d90027001c0094009804600265ba8009803600265c580099702002600a800989b2002605f800984860026120800980660026108800986c2002633a8009801210ea00dc0070037008c00dcb7509410056011801596ea005626c8015800e004a006cb75001b1034006c54f001b1b6c006c0d51129001e011800796ea001e003800d848600361208246800f05ac003c00d000f001c00ac851002b216c00ac85d002b121400ac001002b02fc00ac02d002b008c00acb75002b01d400ac07d002b1b1400acb7d002b2e3400ac719002b0fd400ac243002b07f400ac23f002b016c00acb8b002b004400ac2d7002b0b6c00ac137002b09dc00ac293002b1b0400ac131002b005400dc5550037287c0d2401188d2004200ac0bf002b01d400acb7d002b1b0400ac001002b1c6400ac07d002b2e3400ac6c5002b016c00ac6db002b1d9c00acb8b002b06b400ac731002b1bcc00ac015166d00360b5800c80230d94598400d800e0036428800d9706003642f800d890a003605f800d805a0036011800d96ea003600e800d812a0036121800d847e0036120800d84720036122800d85de0036370800d887600360a4800d8a260036364800d859a0036092800d80220036006801b8996006e261801b8db6006e2498b8a801b2e4c006c0bf001b006c006c73b001b1cc4006c293001b043c006c00d00432e54010c511004314fc010c08100430e2c010c5cf00432e34010c6f30049006e2f2801b8ece006e5c5801b8086006e088801b80420572008c11f00230494008cb9300230004008c1a300231c64008c3c9002307b4008c1e500230b44008c61b00230d44008c0110037144400dc53f003702042e7401196fa00465ca80118036004601b80118676004604181cc800f001c008c2110023008c008cb750023001c008c6d100231e7c008c00100232e04008c0bf002300b4008c3f50023043c008c009002310ec008c6e100230904241400981d2002606c80098e82002635c84aa800f2e04003c485000f0004003c0bf000f00b4003c023000f2dd4003c01d000f0254003c243000f1364003c23f000f0904003c239000f0914003c0070013082c004c1fd001301d4004c07d0013019c004cb7d00131b14004c3c900132e34004c6c100131d9c004c75d0013132c004c00900232e0c008c3f500230424008c10f002303a4008c0dd00230c84008c01100bf0a6402fc2dd00bf0b6c02fc48d00bf11a402fcb3100bf150c1c440118996004624280118b1e004651a8011971600461c680118a7e004628880118022017e5c9805f85d2017e24c805f81be175a004c2ef00131b84004cb8100131214004c1df0013215c004c0c70013002402fc58f00bf152c358400987ee00261fc840a800f008c003c243000f0004003cb75000f0904003c2ef000f1b84003c245000f08e4003c23f000f1364003c095000f2e04003c0bf000f00b4003c0070013132c004c4af001312e4004c53100130244004c0430013) (q (ReplayFast.packedGroup 6 0x1584067c3f5019f01bc067c521019f0c2404f40cd904e033602780cd8486033612083be81931eb4143407f80020a32037c0010b1d01460038d42809f001c5bf404190be01ba00cc3f50031007600e8b82806f13c4363401d97020076128801d89160076143801d809e0072014cb850053206c2ff400d8052003628d800d85520036064800d83b2003603f800d9bc6003626e800d9c96003607a800d9b8e00366ef800d84da0036723800d8b06003615f800d840e003628a800d858a00362cb800d84d60036134800d9c8600362b3800d856e0036102800d9df600362d0800d801a00de0208037806e014607a805184d6014613480518546014602880cd89ca394a063c089018f023c063c0b50d6103060c18ae4817f0fd405fc397017f02142c740bd87c602f62af858e815b179c3ae40ab8eba02ae3b380ab835a1f2a030c061039902a65c980a98b9e02a62d280a98b2a0f4a052c3f70ef1028602180a183ae166a003c00701432e141204035819600d204fc4691661009604c8024806b1b8401a409d94621d4a017c4eb005d026e1fa869680b7016c5c9401b90ae006a013c81b004d017602e8b8a812b064c054400b80162e12008c16d0021024e1fb8186812305b4048c3f701231a4c084404183b201063948040803b07ec00e408387de1a1a030c05500c101f607f807c810310d4040c41108ed01f6065807d816a01f608187b280f702dc03dc0b108f101e64b185f080eb19ec2784073935601ce5318b2a80733e5401cc3d9007101a65c68069883201a61c88069864a0dda033c16d08c9018e0c7833c80bf106c02fc41105c5016e21a812880af030c02bc0c500af1c345be404989960b8201ac16d006b02d401a404788fa011e5e78476808b168c303403b872e0ce201bc1f5006f0a7c1014035876e1eca019c22300671eb4142402d883600b6208802d972600b624a802d85d60732012c097004b2e4c012c3d1004b0f3c012c4550d31008e518853a80432dfc010c9ab0d45007e3018284803b1e5c278400196de000200cc6a50033268400cc9ab003317ac5c6400180020902004c48500131254004cb930013217c004c4990013215c004c67b0013141c22b400180020026121878a8007094428b4001800e00065bf800182da000636e800187ea000600f800186fa0006000800384e6000e0878003800600265c08009851e1dfa001c02100072e4c001c54b0007001c001cb7f00071b74001c16d00070004001c26f00070fd4001c27700071c2c001c49500071524001c01f00070df4001c4690007090c001c80b0007000c004c64100131214004c519001315740044001800e00065bf80018dc2000601080019726000600f800186fa000623480018486000636e800187ea00060b680018a96000600080198032007605a801d892a007623a801d8a4a00762e7801d868e007601d87d680332e4c00cc3f50033043c00cc28b00331e4400cc64100331f5c00cc06f0033003c00cc0230033115c00ccb810033011400cc4350d61003e087800f8d560072000c23f00031514000c00700032dfc000c6e100030084000cb930003007c000cb2b00030064000cb8d0003298c000c16d00031b74000c1af00030004007c37d001f0d5c007c243001f0fd4007c54b001f068c007c19f001f09e4007c737001f2df4007c011001f043c007c62b001f003c012c53f004b0ea4012c3a1004b2e2c012c89b004b108c012c61d004b0624012c67f004b19140c0400f8996003e298800f8ec6003e36d800f86b2003e116800e8047202c011c00300471954320401982da0066003801996fe006637080198dba00660108019803e00661be801988d200661218019972600661fa80198a96006600a8019811e006605a8019821e0066358801980aa00660248019970200664058019800600663eb845680032e4c000c3f500031514000c54b00030064000cb8d00030054000c08f000302d4000c6b100032e04000c001047d00860118021804200965c18025800e00965bf80258dc2009636e802587ea00960b680258a960096121802581f200965c0802584a200962f58025881e0096358802589e200960278025904a0cfa011c023004b2bd4012c007004b2dfc012c6e1004b1b74012c3f5004b05b4012c54b004b2e34012c9ab004b00b4012c1a3004b067c012c279004b0044012c02500672e04019c0f9048500965bf802596fa0096315802587ea0096087802581b200961ac8025875200961d08025971600960ba8025913600960128033946a0602016c023005b2e34016c469005b0084016c243005b03e4016cb83005b2e04016c251005b1514016c007005b2dfc016c6e1005b1024016c9ab005b1b74016c3f5005b05b4016c54b005b1524016c02d006700cc01ac825006b1f5c01ac49d006b115c01ac0bb006b02cc23c4033970600ce2b18033862200ce07b803385b600ce03d80338d5e03f2016cb83005b2e04016c251005b001c016cb7f005b152c016c549005b00b4019c5650067158c019c12b01dd00b65c1802d970200b6128802d800e00b65bf802d8a9600b6412802d8fae00b638e849c804b2df4012cb7f004b19fc012c1d1004b053c30f401f800e007e5bf801f9356007e00f8b8c80471514011c37d00470634011c01f171900862a280218cee008608d8021971a) (ReplayFast.packedGroup 6 0x21440294057819a015e00c805787ea015e41280578002015e06380578f72015e01d80578996015e071805781fe2bc2029cb8300a72e04029c095015d007600a801d8d820076069801d81b6007606c801d803a014e5c58053946a014e00a8053847e014e41280538002014e14080538346014e3ae8242800f0054003c6c1000f00b4003c019000f001c029c0d300a7036c029c0d900a70074029cb8b00a7014c02bcb8300af015c032cb9300cb2d7c33b4057802a015e1fa805781aa015e08780578032015e5b780579706015e0698057805a015e035805780e2015e5c080579706015e00a8057805a015e41280578002015e4288057812a015e088805781f2015e341805780ca015e1a7805680e30054038c00100e3018c0014053946a014e44d805381a6014e0738053802a014e0168053847e014e41280538002014e14080538346014e0cf80538b5a014e5b78053850e014e2f7805382b2014e12880539702014e03b8b2a803b005400ec825003b000400ec073003b0e8400ec4c3003b02e400ecb6f003b014c00ec281003b1cdc00ecb93003b090c00ec241003b1f5c00ec3b30039014e19b805383be014e03e805381c6014e04180538b82014e5c980538ba203b2003c00700a70054029c00100a72dbc029c74d023500561218015848200564128015802a014e5b7805380e2014e0d180538196014e05a805387ea014e000805385de014e123805381c6014e3c980538152014e2c780538b92002200ac243002b0054029c0cb00a7014c05ecb6f017b090405ec825017b01c405ec001017b091c05ec2ef017b03ec05ec0e3015308fc054c3f501532094054c08301ad01d60568b8a80a70904029cb6f00a709d4029c0cb00a70314029c0b500a700b4029c82500a701c4029c24700a701d4029c2ef00a70064029cb8d00a7038c029c09f00a70454029c00900a7020c5c54015802a014e5b780538486014e4128053848e090200ac001002b031400acb7d002b1c6400ac289002b032c00ac0b5002b121400ac0fb002b126400ac241002b2e4c00ac243002b046400ac877002b0054029cb8d00a7039c029c3f500a7038c029c16d00a711d4029c3a900a7019c029c6a500a708fc029cc0b00a71c24029c02d00a72094029c08300a72e2c029c89b00a7044c029c1bd00a71bcc029c5f700a71d7c029c73b019d00b6121802d823a00b60d1802d81e600b6242802d848200b61fa802d800200b60168053818a014e065805396fa014e38c80538232014e144805381f6014e0b6805381c6014e24c805388ea014e23c80538152014e5c980538822014e2908053817a13c2016c11d005b068c016c0f3005b1214016c3f5005b00b4029cb8100a7047c029cb8300a7215c029c1df00a701bc029c0530243186c090c25300fd047e128807e805b0474016c1a3005b03cc016c485005b0004016c851005b217c016c365005b2e0c016c07f005b13bc016411d8486047608e811f8482046208ec0f3023b21dc08dc0a100bd0466412811996de0bba016c5b1005b096c01640f3848603ce41280f3848203ce5b7864081af02b45c540af869602be08880af83c213fa03ac0cb00eb02d403ac3f500eb209403ac07100eb0bbc03ac64100eb038c03ac01500eb121403ac35500eb2e4c03ac00900eb217c03ac07b00e900560b6801581c6005202fcb8100bf05b402fc3f500bf209402fc00100bf090c02fc24100bf1f5c02fc23f00bf1e4c02fc64100bf163c02fc1df00bf007402fc05f015f2e2c056ca350159017e1fa805f8002017e0b6805f904a017e3c9805f8b1e017e2b2805f819a017e063805f81c6017e1d0805f8106017e256805f8f8a017e391805f96fa017e352805f815e017e021805f8aaa017e081805f89e2017e3b3805f9456017e50f805f82ae017e02f82b48143038c050c16d01432dbc050c0cd01430fd4050c82501430004050c24301430904050cbe30143035c050c79301430ecc050cb8b0143163c050cb9301430e84050c08501431c8c050ca310141035e12180d7847e035e51a81f880fb209403ec63d048101ce261807387f201ba00dc243003709041774003904a000e1fa80038006006e02784d880070004001c7b9000701cc001c4b900070f34001c4af00071584001c07d0007000c00dc8250037186c00dc2410037090c00dc5c500370dc400dc01b01af014c04f407d904a1f5a039c00100e70334039c7b900e70fd4039c82500e7090c039c24100e714c4039c4d900e703d4039c72300e71e4c039c07d01ad000e0018b8280cb2e04032cab50c5901467f1805180ca01461078051968a03ca027c3bd009d006600c804e801b014400640298052013a02bc073009d008602b804e800f001c0104035806a013a033c067009d04561b9804e82270dac027411186d2013a086c78d009d041600382b28207097402741018dfa013a07fc007088903f60a9804e81f319fc027406d80da013a07bc423009d03d61b0804e81e30f0402740ef800e187a074c9ab009d039e315804e81c71b8402740e18dbe013a06fc6d5009d037636e804e81b719c402740d98cba013a06ac663009d034e337804e81931ab4027409584460322019c85100672094019c095006700cc069c0010115034606387b2819f013c067c397019f2e34067c9ab019f2e04067cb93019f))) (q (q (ReplayFast.packedGroup 6 0x8c006c0cd001b00f4006cb7d001b004c006c00d005b010c016c39b005b0134016c659005b1d9c016c645005b0d04016c1a3005b1c64016c473005b1a94016c035005b06bc016c10f005b0a2c016c05509a10036412800d80460032014c2410f15008e07a8240801b0334006c013001b0e843914005833600160cb8005819a001641280058486001626c800580260016002800d970200361a7800d804600360068b8a804728d4011c5e700470c74011c76900470c7c1994005819a00161218005904a001600d800589b20016009800580020016011800581860016062800596fa001638480058052001608580058b2600160758005800a00b6006802d971600b6324802d946a00b62f3802d86ce00b63b4802d8bc200b6236802d82ae00b6064821680532094014c24300531364014c01300530314014cb7d00531c24014c1d7005302b4014c00d1715008e06680238486008e41280238036008e26c80238026008e08480238022008e0eb802382a2008e51a8023971600361d0800d904a0036121800d8006003626c800d833600360cb800d819a0036009800d801a008e5c08023869e008e1cd8722801b2094006c4d9001b0334006c03d001b2df4006c709001b0e84006c003001b090c006c013001b031c006c023001b0034014c4d100532e4c014c23f005300b4014c5dd0eb9008e0098023904a008e26c802387420402006cb2b001b0d5c006c09f001b2cc4006c0cd001b004c006c825001b1364006c001001b0e84006c241001b090c006c247001b000c006c19b001b0034011cb9300470344011c0cb00450036598800d87420036412800d84820036121800d848e0036001800d967a0036576800d946a0036598800d904a0036120800d84860036123800d80720036758800d89b200363eb800d80360036595800d951e00360ce800d86ae00360d7800d813e00367d0800da0060036066800d80260036688800d8cee00361d8800d968200365c1800d9cf600365c0800d9fb60036323800d8df60036017800d88ae003616d800d8052003627d800d83fa0036064800d8002003601e800d847e0036695800d9ff2003601d800d96fa0036131800d9b7a0036028800d88f60036384800d801a010605980419c72010601580418156040a01dc03d00772df401dc0330077039c034402d819a00b6009802d904a00b651a802d971600b6121802d848200b626c802d800600b6123802d876200b6016803b8f8a00ee23a803b970200ee20d8033818e0022017ca1f005f28ac017c825005f2dbc017c499005f096c017c107005f1a7c017c19b005f06bc017cb37005f1bcc017c241005f2e34017c01d0c7900b604f802d8b4e1f12014cb8b005300f4014cb7d00531c24014c82500531214014c8730053217c014c45700530b6c014cb81005300a4016c0ef005b03c4016c02b005b164c016c5f3005b05641cd4029818600a60698029851607ea011c48500470e84011c00100470334011cb9300472094011c473004700f4011cb7d00470344011c0990047025c011c02f00470274011caed0047118c011c0570fc50076279801d81c600761cb801d96de00760b6801d883e00762f6801d8f8a0076023801d876e00765c5801d816e007651a801d8b62007641280a48033021c00cc08f003301ec00cc4110033002423c4015890a00562fa8015970200561b2801580820182003c4a308e9000e071800396ea006a000c00100072094001cb6f09b100065b78001805a000600c80018002000e354801c8003001c000cb7d00030334000c03d00032e2c000c01500030fd4000c1090003010c000c01900032e4c000c01d0003067c000c015000300b4000c00100070a04001c07f000706bc001c02300070394001c003005300cc5c0400384a6000a011c825004708fc011ca3500471d74121401d800e00765be801d819a007601e801d9716007651a801d802a00761fa801d82120076021801d833e0076016801d8032007611f801d904a0076000801d97060076140801d871200765c0801d835e0076014801d8e3600761a7801d8ebe090a003c015000f08fc003c825000f0004003c6c1000f001c00ec74d0045001e00a800787ea001e003801d821e00765b780cc800f001c00ecb8d003b13cc00ec015003b1b0400ec825003b000400ecb6f003b007401dc74d007700ec029cb9300a7014c02fc4cb0051014e05f805381c6006a01dc02d00772dbc01dc0190077005401dc1af00772cac01dc23f0077209401dc001007700a401dc19d0077041c01dc2430077006c01dc05f00770dec1434029847e00a641280298eba090a00ecb6f003b00b400ec019003b2e0c00ec01d00532e4c33b401d97060076003801d971a00765b7801d803a00a600a8029847e00a63608029805a00a600c8029904a00a60298029866e00a6564802980e600a65958029835e00a65c5802980f200a6014803b970200ee559803b956a00ee29c803b820a00ee0d380a080530004014c82500530054014c02d00530064014cb310053027c014c3f500530cdc014c06f005312e4014c05700530334014c0c7005301c4014c03b005300a41204057890a015e4288057905e015e08b80579702015e081806280a70fd4029c39700a70964029cb8300a72dbc029c01500a72094029c00100a7015c029cb8100a7) (ReplayFast.packedGroup 6 0x5e41280178012005e5b7801789b2005e00a8017809e005e00b801f818e007e0658007970a001e000800796de001e41280078fae001e26c80078486001e00c800781ea001e0d78007813e001e00280079662001e003801d8682007659e8aec802f007c00bc001002f2e1400bc009002f005400bcb6f002f08fc00bc825002f136400bc109002f010c00bc243002f03d400bc04f002f005c00ec7d7003b006400ec003003b1ac400ec021003b06bc00ec005003b0d0400ec433003b0c7400ec01d0eb9008603180218042008e0d0802381460a1a010cbe300430a14010c49900430c24010c52300431494010c52900430094239401f970a007e004801f96de007e412801f89b2007e027809e802f2e1400bc825002f002400bcb6f002f136400bc337002f026c00bc04f002f027c00bcb85002f090c00bc001002f08fc00bc825002f03d400bcb6f002f005400bc337002f026c00bc7d7002f136400bcbe3002f000c00bc017003f10cc00fc02b003f031c00fc75d003f068c00fc48b003f007c010cb830043032c010c371000d005e5c28017904a005e07a801796de005e19b80178136005e00c80178996005e32280179462005e23a8017810a005e05380179726005e1b8801789e2005e24c8017851a005e16d81fa8013003c5c2400180022e12001cb850007000c004cb6f0025000e0018009816e00260588009970a0026121800980ce00265b7878a8007000c004c08f0013021c004cb850013090c004cb6f0013002400bcb81002f00b400bc85f002f203c00bc485002f13640034009970a00265b78009800600260478009810e00261218009802e0026123800985de002626c80098fae0026003800990ae002624c80098012008622b80218c8a008605d80218166011a003cb93000f1254003c2fd000f008c003400996de00263eb8009811e002604380099706002612880098012008622b802185b60086059802183f600860338021804e0086052848a802f20945c24003970a000e4128002802b2dbc066400f8482003e412800f801e0056121801596de0bba007c017001f154c007c031001f0904007c16d001f0374007c00f002b00cc00acb7d002b031400ac667002b2dbc00ac243002b209400ac553002b000400ac0a5002b2bb400ac0150043091c010c33700432e04010c48500431264010c05b0d61005e000801796de005e06680178042005e0b68017801e005e00b802f96fa00be0cf802f818a00be01e802f853a00be5c5802f8c9200be4b1802f92ae00be036802f848600be5c1802f802a125a010cb6f0043209400d4017904a005e5b78017819a005e000801782da005e071801781be005e007801796fa005e0cf8017818a005e01e8017853a005e14080179716005e51a80178c92005e3a780178026005e06080178316005e01f80178486005e3eb8017800a005e00c8017802a005e00b8021863a008624c80219702008638d802182ca00860da80218eda00860ea802184c20086239802195fa00860b98256803b06d407240198c82090200bc681002f031400bc001002f024400bc81b15c9003e071800f81ba003e070800f81be003e0b6800f904a003e00780178112005e20d801787d2005e06580178096005e2a980178022005e08480178e9a005e00b8019803a00663e2801988e600665c6801997160066074801987520066322801981ce0066455801981ee006608a80198c3a006630880198bde006608680198de200660b880198272006609a80198b5a00660b180ac801f0164007c019001f21cc007c013001f0054007401980b200664128019848200663208242801f0374007c16d001f2e04007c0c7001f038c007c5ed001f2e34007c0e7001f0004007c825001f0064007c5f5001f1ac4007c1cd001f1174007c02f001f2e2c007c115001f0084007c1a3001f00d4007c067001f11d4007c6a5001f0ea4007c00f0e9d00d624280358cf600d613980fa805f2e04017c0e3005f0374017c16d005f1f14017c3a1005f00bc23a4033904a00ce120803381c600ce06e803382da00ce51a80338c8a00ce5c5803387e200ce3e2803388ea00ce121803396de00ce00a8033848e00ce5c0802f8b4e00ca011c3370135005600a8023848200b200ac02f002b203c00ac023002b217c00ac851002b0d9400a402f901e00be12082ee802b05b400ac02f002b2e4c00ac16d002b203c00ac081002b00d400ac0150073004c2394015819a005620d8015802a00e6087803988a600e60498518805f2e4c017c485005f0334017c001005f203c017c3a1005f2e2c017c74f005f0cdc017c4a9005f0a5c017c05b005f1154017c45b005f10f4017c51f005f13c4017c10f005f16c4017c553002900b65c2802d901e091a014c8130115003e5c6800f9716003e2f3800f821e003e22e800f8186003e010800f96fa003e07e800f8e3e003e44d800f837a003e02e81d4801b2094006c001001b004c006c023001b00b4006c00d001f00bc007c3a1001f00a4007c825001f008c007c0cd001f11cc007c4d1001f05e4007c035001f106c007c10f001f003c01cc055007300e401dc2410c8100e6242803990a200e61b28456805f2094017c3a1005f0904017c473005f091c017c6a5005f1fb4017c1af005f1c5c1a7402d886a00b61d08474801b00a4006c825001b)) (q (ReplayFast.packedGroup 4 0xe41280038016000e5b780038032000e26c8003800a000e0018009972600260278009835e002600e8b3080072e14001c0030013002c004cb6f00130014004c82500131f5c004c4d90013090c004c01900130054004c0f500130024006cb81001b001c006c04f001b0114006c1af001b2cc4006c341001b2d14006c463001b0c24006c525001b11cc006c09901a1002e0078b8480132e14004c24300130004004c80f00130ecc004cb930013001c004c009001705b4005c0dd00172dbc005c00d00170064005cb8b001728d4005c74f00171fb4005c23f063900265c28009901e00265b7801a800f2e14003cb6f000f004c5c240038012000e5c280038486000e0008003847e000e412800396de000e26c8003802e000e5c08003803e000e02780038766000e5c980038006001e0d780078052001e006800781ca01d2001cb850007090c001c01700072e04001c23f00072094001c01f00070ecc001cb9300072dbc001c78b00072f8c001c70500072df4001c003000f032c003c011000f0a04003c74d000f1cdc003c795000f01243ae4003970a000e12180038012000e00b80039702000e00580039706000e412800396de000e26c80038006001e00f8007809e001e01b8007811a001a00fcb6f0025005e5c2801796de005e0098017970a) (ReplayFast.packedGroup 0 0x482000600380018002000e5c280038486))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2210000000000000100002000000000100020002000000001122200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2210000000000000100002000000000100020002000000001122200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2210000000000000100002000000000100020002000000001122200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 49, 53, 56, 60, 97, 113, 128, 169, 188, 244, 249, 253] 0x2210000000000000100002000000000100020002000000001122200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ false
    have hv : Q7.OrbitH7.ext p d 24 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 122 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635469893)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0xde1ac1782b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23a4738c9)) (.fork (leaf 0x2022043c861) (leaf 0x140850))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd2d9e33a)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21b435865) (leaf 0x138840))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xb355f2bc)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x16e27c4c897) (leaf 0x14785e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xea5cd252)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x110619430))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1662ac51883) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15e2444788b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xdfdb824c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea39452865)) (.fork (leaf 0xea1cc2a835) (leaf 0x12c651278))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc3d802fe)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d81b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12e82c)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ea35462855)) (.fork (leaf 0xd219431845) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x107131) (leaf 0x20238440861)) (.fork (leaf 0x1822844f821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x19623445883) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12581a)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xbc5712e0)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x5b036)) (.fork (leaf 0x1b22e44c889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xf1ddc256)) (leaf 0x1111c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be36c6589b)) (.fork (leaf 0x1d21a433865) (leaf 0x115623444))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee39c6b8c7)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13a2644a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe45c1380)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ce38c638a7)) (.fork (leaf 0x108177) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcb58f240)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14e86c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xff5f73ec)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635c69893)) (.fork (leaf 0xce19431823) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1620c417811) (leaf 0xba15426845)) (.fork (leaf 0x1c22844f89d) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13224444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd65a5348)) (leaf 0x17e2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba3546685d)) (.fork (leaf 0x1da1b43584d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x11b806)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe214426849) (leaf 0xee5d5254)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1b235c64859)) (.fork (leaf 0x1ce1dc33847) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x17a2ec568ab)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a22c448889) (leaf 0x144858))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe25bd24e)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ea1d432855) (leaf 0x13065927a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc758730c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xda1341680d)) (.fork (leaf 0x13a26c4681d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xfcdf225c)) (leaf 0x1da334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b235c698c7)) (.fork (leaf 0xd219422825) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822844e821) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x13a2344580d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdcdb2362)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e6394718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x128649276))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc05792f0)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62744d88b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf5de4258)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d21a432849) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1d239c728e3)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe75c7250)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61cc2d83b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xcf597242)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7a0d416825)) (.fork (leaf 0x13e26c4b88f) (leaf 0x150870))) (.fork (.fork (leaf 0x10615d) (leaf 0x1025fd3f8)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021842c851) (leaf 0x106605262))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x720dc1a833)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1d239c54869)) (.fork (leaf 0x18622c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xd4da2246)) (leaf 0x1722dc59897)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fa3746d89d)) (.fork (leaf 0xda1ac3282d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb5563234)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x110a1f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12a8a4)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1da394568a5)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14224447889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe0dba24c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21d42a835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11f88e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x19222424809)) (.fork (leaf 0x1422744d895) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xfb5ef3dc)) (leaf 0x1ba344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ca1d432863) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x760d419823) (leaf 0x2023e440879)) (.fork (leaf 0x1422744c821) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1962ac45883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdbdb035e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1e639c728e3)) (.fork (leaf 0x108a0f) (leaf 0x126645274))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x11d80a)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x72064)) (.fork (leaf 0x13e2744d81b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf3de0258)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d21c434865) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1aa2744a893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe65c5250)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec3585b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc611421803) (leaf 0xcd593242)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x130830)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1c61ac32863) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1621041882d) (leaf 0xa213c2684b)) (.fork (leaf 0x14227c4c821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1da3945686d)) (.fork (leaf 0x19226444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21bc3582f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xb956b236)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x4e01c)) (.fork (leaf 0x1b22644b889) (leaf 0x149862))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12b8a6)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b23544c859)) (.fork (leaf 0xe21a433865) (leaf 0x114621440))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee3cc5b8b3)) (leaf 0x1161a5))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1a625449883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe35bf37c)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfe1dc33837) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x120890)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ba2844e81d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xfe5f525e)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 2 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(bitC h 17 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x134838))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15629451883) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12689c)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x11e88c)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b627c4d893) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf7de825a)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61b43584b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb155b2b4)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023e47a8b9)) (.fork (leaf 0x115195) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x129822)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021f43d85d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd159b244)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e25c4781f) (leaf 0x151872))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1035ff3fc)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 0 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e635469893)) (.fork (leaf 0x1021842f859) (leaf 0x105e04262))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1622b41882d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23a473869)) (.fork (leaf 0x12622c41803) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x123896)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1b435865) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xb4561234)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeb5cf252)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f636c5d89b)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x145683286))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe05b924c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf21d432855) (leaf 0x12d653278))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc4d82302)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1322240c809)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xfadee25c)) (leaf 0x1121cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 21 3 (by decide))⟩,(bitC h 36 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ca1a432863) (leaf 0x1338b6))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf61cc35863)) (.fork (leaf 0x1822844e899) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x2023c4778b1)) (.fork (leaf 0x19623c45883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdb5af24a)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x125643484))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xbd5732e4)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x6704e)) (.fork (leaf 0x17627c4e89b) (leaf 0x14a864))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x12c828)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1b634c6589b)) (.fork (leaf 0x1d21e434867) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b235c6a8d3)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14585a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1288a0)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1de39c638a7)) (.fork (leaf 0x1021e42c839) (leaf 0x13466127c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x121812)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xffdf83ee)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e636c698c3)) (.fork (leaf 0xd619431843) (leaf 0x10960b414))) (.fork (.fork (leaf 0x820c416829) (leaf 0xea1942a845)) (.fork (leaf 0x1822844f899) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1da394668ad)) (.fork (leaf 0x19224444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0x107147) (leaf 0x124898)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1da1b42682d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb8569236)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x7)) (.fork (leaf 0x1422644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb615429813) (leaf 0xeedd63aa)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ce19c23827) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x12e25449883) (leaf 0x148689288))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe2dbe37a)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21dc33837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc8589310)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ba2844e88d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12f82e)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be3646b897)) (.fork (leaf 0xda19422825) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15a2744888d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdd5b3364)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61ec39863) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xc157b2f4)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x640a813024043084)) (.fork (leaf 0x1b62744d81b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12d8aa)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf61bc3686b) (leaf 0x1378be))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc738e3)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1aa2744a815) (leaf 0x14685c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe7dc8250)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x122894)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x15a29416825)) (.fork (leaf 0x1be27c4d88f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x102dfe3fa)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 15 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b635c69853)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x107607262))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c4e891) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x18624c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd5da4246)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1b43584d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb6565234)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148860))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xed5d3254)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ce19c31847) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de39c578a7)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1a224446889) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x12781e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfa1d42a835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc6d8623e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2744d895) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xfbdf03de)) (leaf 0x1a23346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ca19431825) (leaf 0x10d613266))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844e891) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x15a2444688b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdc5b1360)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021c434851) (leaf 0x13b846))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbf57723a)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x79072)) (.fork (leaf 0x1b62744d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf4de2258)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21a432829) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2744c895) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe6dc6250)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xce595242)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1422741081d)) (.fork (leaf 0x1be2844f897) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x101dfc260)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3646a855)) (.fork (leaf 0xd619c31843) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0xde1ac2784b)) (.fork (leaf 0x1c22844f891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1da3345686d)) (.fork (leaf 0x11e23445883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be36c6b89f)) (.fork (leaf 0xde1ac3382f) (leaf 0x13a844))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xba56d236)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x5602c)) (.fork (leaf 0x1b22644a889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x103153) (leaf 0xf0dda256)) (leaf 0x388350660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1151d9)) (.fork (leaf 0xd219c32849) (leaf 0x114e22442))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ba354668c5)) (leaf 0x1ce2bc548a7))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16626c49883) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe3dc037e)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1de39c718c7)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x10ca17) (leaf 0xca58d240)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xfedf63ea)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(inc h 18 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(bitC h 43 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1c629451883) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2744680d) (leaf 0x143856))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdf5b724c)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3b472865)) (.fork (leaf 0xea1cc32835) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc357f23c)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x12620c09803)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf8dea25a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xf61ac3184b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb255d2b8)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16e2644b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe95cb252)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021f42e83d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd1d9c336)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xee19c1b827)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x103e003fe)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e6354698c3)) (.fork (leaf 0x10c15f) (leaf 0x105603262))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x20220438841) (leaf 0x1408d0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x123816)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21b43584d) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x11a804)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xeadce252)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1be36c4f89b)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e27c4888f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xda14426845) (leaf 0xdfdb836e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ea1d439835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc4581300)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x12222408809)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12e8ac)) (leaf 0x3943a8670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3544a855)) (.fork (leaf 0xd219431825) (leaf 0x133836))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0xda1ac32863)) (.fork (leaf 0x1c22844f821) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1de39c5786f)) (.fork (leaf 0x13623c45883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12589a)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be36c4f85f)) (.fork (leaf 0xde1ac2782f) (leaf 0x125643274))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xbcd722e2)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x6604c)) (.fork (leaf 0x13e2744d893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xb215429845) (leaf 0xf25dd256)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be36c6585b)) (.fork (leaf 0x1d21c434867) (leaf 0x13683c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ba36c668cb)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2644a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x128820)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021e43b859) (leaf 0x133e604be))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xcbd9031e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e635c69853)) (.fork (leaf 0xe61ac32863) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0xda19426845)) (.fork (leaf 0x14227c4e821) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x15224444809) (leaf 0x13be70280))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x124818)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3544e85d)) (.fork (leaf 0xda1942682d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xb7d68236)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x85)) (.fork (leaf 0x13225c4a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb615429843) (leaf 0xee5d53a8)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f23646b899)) (.fork (leaf 0x1ce1dc33827) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1722dc5a8b3)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x340580a012223846010) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xe2dbe24e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ea1d432835) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc7d8830e)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17a2744d81d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfcdf23e2)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ca1d436865) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1da3345688d)) (.fork (leaf 0x1c22844e821) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f63cc718b3)) (.fork (leaf 0x19a2b44688b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdd5b324a)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61d439863) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc0d7a2f2)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2402803004003004)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12d82a)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d21a432829) (leaf 0x13783e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc728e3)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x112a23)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe75c738c)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61ac2d83b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xca12422843) (leaf 0x122814)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xda19416825)) (.fork (leaf 0x13e26c4b81f) (leaf 0x1508f0))) (.fork (.fork (leaf 0x10815d) (leaf 0x102dfe260)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635c69893)) (.fork (leaf 0x10218428821) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820c417811) (leaf 0xf61cc1d833)) (.fork (leaf 0x14227c4e899) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d239454869)) (.fork (leaf 0x14624c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x105145) (leaf 0xd55a3246)) (leaf 0x1722dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23746689d)) (.fork (leaf 0x1da1b435865) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb5d64234)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xecdd2254)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ce1dc33863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x17e2dc578a7)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16224447889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe0dba372)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1d432835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc658523e)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2844e89b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xfbdf025c)) (leaf 0x1da344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xca18c22825) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x760d419813) (leaf 0x2023f44087d)) (.fork (leaf 0x1822844e891) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdc5b124a)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021c436851) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x11d88a)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7506a)) (.fork (leaf 0x1762744d893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf45e1258)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21a432849) (leaf 0x11762744c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c6b8d3)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe65c5388)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfa1ec3583b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xcdd94242)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227c4d897) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1308b0)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3646a895)) (.fork (leaf 0xe619431823) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1620c416811) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822844f891) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1922a444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd8daa248)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xde1ac3384f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xb9d6c236)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x4f01e)) (.fork (leaf 0x1422644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0xf05d9256)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0xf21a433865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f63cc5d8b3)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3545a875)) (.fork (leaf 0x13625c49883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe3dc024e)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d239c63867)) (.fork (leaf 0x1ee1dc33837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc9d8c240)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xba1540e815)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfedf625e)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(inc h 18 3 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1348b8))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1be35c4f897)) (.fork (leaf 0x16629451883) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2744680d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdedb624c)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3a472865)) (.fork (leaf 0xea1cc32855) (leaf 0x13c848))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc2d7e23c)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x11620c05803)) (.fork (leaf 0x17627c4d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf85e925a)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xf61bc35863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xb1d5c2b6)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1fa3ec798db)) (.fork (leaf 0x13e2644b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1298a2)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1d239c72869)) (.fork (leaf 0x1021f43d83d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd1d9c244)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xde19c17827)) (.fork (leaf 0x17e27c4b81f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x103e00260)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021842e851) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d239c64869)) (.fork (leaf 0x14622c41803) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd45a1246)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ba36c6685d)) (.fork (leaf 0xda1ac3284d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb4d62234)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f636c5d87b)) (.fork (leaf 0x16e27c4b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12a824)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ce1a433827) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x17a2d4568a5)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x145683504))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xe05b9370)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21d432835) (leaf 0x12de54278))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11f80e)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x15222414809)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xfb5ef25c)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xea19431845) (leaf 0x10c611266))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c440871)) (.fork (leaf 0x1c22844e899) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x2023c4748d1)) (.fork (leaf 0x15626c45883) (leaf 0x142854))) (.fork (.fork (leaf 0xd214424809) (leaf 0xdbdb024a)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x116a2b)) (.fork (leaf 0xde19c2782f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xbdd742e6)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x6a054)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12c8a8)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xe21a432849) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ba36c6a8d3)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2744a893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa611421803) (leaf 0x121892)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1005f93f0)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e636c69893)) (.fork (leaf 0xd619431823) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1620c416829) (leaf 0xde19c27847)) (.fork (leaf 0x1c22844f899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1da3946686d)) (.fork (leaf 0x15226444809) (leaf 0x141852))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd7da8248)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21bc3584f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xb8d6a236)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x87)) (.fork (leaf 0x1722644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12b826)) (leaf 0x1ca33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235464859)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11462126a))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x17e2ec5b8b3)) (leaf 0x3483905a0a814a28842024))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16625449883) (leaf 0x148689510))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe35bf24e)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xee1cc33837) (leaf 0x13e84c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x120810)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xde13c1780f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12f8ae)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(inc h 2 4 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 82 [81, 84, 90, 66, 114, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1ca1b432825) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba3544e895)) (.fork (leaf 0x1101a1) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12681c)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11e80c)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17627c4d893) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xf75e725a)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61b435863) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb0d5a2b2)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe7dc838e)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd0d9a244)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xea1941a825)) (.fork (leaf 0x17e27c4d81f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1035ff260)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0xd619c32863) (leaf 0x1328b4))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x20230440841)) (.fork (leaf 0x1822844f89d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1161e9)) (.fork (leaf 0x18628c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd5da4346)) (leaf 0x17e2dc598a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3546689d)) (.fork (leaf 0xda1ac2682d) (leaf 0x139842))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb6d66234)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xeddd4254)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1c23646b899)) (.fork (leaf 0x1ce19c31827) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1622bc568ab)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16228448889) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x12789e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de3a4738e3)) (.fork (leaf 0xea1942a835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc758723e)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x13a2340e80d)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xfc5f13e0)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(bitC h 51 1 4 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1a432825) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14227448821) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f63d4798b3)) (.fork (leaf 0x15a2744688b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdcdb224a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce39471863)) (.fork (leaf 0x1021c428831) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xbfd782ee)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2102202402803004)) (.fork (leaf 0x1762744d88b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf55e3258)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d21e434865) (leaf 0x11862926c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63cc6d8d3)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2744c895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xf61cc3583b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xced96242)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x14227c1081f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1025fd260)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ea3746a855)) (.fork (leaf 0xd619c31823) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0xf61ac2d84b)) (.fork (leaf 0x14227c48821) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e23bc738af)) (.fork (leaf 0x13623445883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd9dac248)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be36c6b85f)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xbbd702de)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x5702e)) (.fork (leaf 0x1b22844c889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x108153) (leaf 0xf15db256)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xd219c32829) (leaf 0x11562326a))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1da394668c5)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe45c124e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de39c71867)) (.fork (leaf 0x106a0b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xcad8e240)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xea1541a815)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xff5f725e)) (leaf 0x1ba3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 18 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x390360680ca18822024) (leaf 0x110619268))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x14227c4e89b)) (.fork (leaf 0x16629c51883) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2b44680d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea39462865)) (.fork (leaf 0x1ea1d439865) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xc357f2fc)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x14620c11803)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf95eb25a)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xb2d5e2ba)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1ae2644b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe9dcc252)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23a473869)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd259d338)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x620bc1682b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x131832)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 9 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x298441f451f83e2267a28ec9ad1271146e4cc80990566041228cc8b5116e0c9a28bc965135914562f189988a27225c44d89b88a1f21242874511863220ac287c84b06690e664cf86b3149a1ab21cac13b027a0ca218cc9a7104e0c644154393872a0e4c192439787320e5c192450d87f60ffc436450b86ea0dec19445099c62390220fc41f1935141e20f8c988a0b107c64b4503883e3252280c41f19250ec61d88bb089ff0ec45d744fd87622eb227dc3b1175513e61d88ba8879f0f3c5d144e9879e2e82272c3cf173d138e1e78b9c89c30f3c5cd43df87be2e1226ec3df1705136e1ef8b8089b30f7c5bf44d787be2df226ac00b16e9130e20e8b1c8973107458d44b3883a2c62257c41d162d12b60fa8afa8817102c57544ab88162ba2206c40d15b910a62068ada87db2b3421483ed157d12562148aba8923264c3cd44579326195a228c9930aed0c4e4ca8312814f26540534067932a019a026c991009911362df89830e7d112e4cf84a50893197435844378262266a219ccad0f4e32ba20fcc8f0002324220dc1ed133d102616982d7133e199c38c402b933604b40158132880f268c1ab804f06bd0fce5798af5013b15d404e89a687bf2de41a48b7a879f2e5c5cc866a87932e1c4fa8b8883872ecc5da81b7836e070c4ce8681133d0ec65d2834f174d04765b28b63166e27b459c4113969a044c5a7400b80162d7c5a68b4f046a002c202841d16be04745868b1d165e002c20e81f516be04745b08b45168e2cdc59c8b2b163610cc5854235964227ac591411d969e2d3458189e31609002e21b811d083a2c7c2028b1108362c042058af1046a0f241e783df07e60ec40058e3f1c7a2a02005c00b151d0ec61d88a9c87e7101c55343df87e62ad21e7c3df15890f261e48ad4846b1024571411d883a10140fa840b081a2ccc59a8b2116462c745868b0f16062c1457e8aeb15ba04741f683cf157a2afc55c8aad046a2aaa08ecacd158e2b2408e841e886f107420281f516922d2c59b8b3908622cbc58e8b0f08672bec57989dd15e910c659c8b371642279c591442988522aa41a18aaa88530f3c556441f8be2266a20ecb1306962c52202c1f508362bfa0fac41d083e10141f683cf159e2b445648abd157e2ae455681f51555107e2068ade883b102c576441b883610342048ae08837102c577440d95ae000c56c440b95ca0d1c57344098792101456943c987be0f2456143df87e60f7c55943f3880e0fcc5524407880e102471e8e3b14fd10260058a8c880f0ec454d440587920fb456043c987be0f2455843df87e60f7c55143f387e6101471d8e3914f910160058a8a87e70ec454c43ed87920f3c55743c987be0f2455043df87be0fb471c8e3714f50fb60058a8887bf0ec454b43cf87922a7c1e783df1c6a38cc53b43df80162a121e7c3b115250f261e483cf1c6e38d453c43cf80162a1a1e4ca9507632654548400b93222a0a004c009145a002a1d3c0091456002a1c8c0091452002a1c7c009144e002a1aec0091442002a003c009141e002a002c0051392001a1a7c005138e001a1a5c005138a001a001c0051386001a000c0011382000a1a4c001137e000a1a3c001137a000a1a1c0011376000a19ac997132626d2194c995132226ca193c993132e26c2192c991132a26ba191c97900150c864ba800a863f24a4005431d924a002a18dc7b7000d0c663d98006862f1ec400343038f5a001a178c78300050bbe3be800285db1ddc00142eb8eea002a174c77300150b9e33b800685cb19d400342e38ce6001a16fc671000d0b6e337800685a3191400142c98c82000a162c63900050aa62d080068543167c00342998b3a001a13fc599000d09f62cb800684f7164c003426f8aba000a136c55b000509ae2ab800284d3153c00342678a9a001a132c54b000d09762a4800684a714a400142438a4e000a11ec525000508e62918002846f148400142358a3e000a0fac51d000507ce003851b000907a600385190009073e00385170009072e0038515000906b600385130009069600385110009068e001850f00010686001850d0001067e001850b0001067600185090001066e00185070001066600185050001065e00485030015065627c8008832713940044191881200220c0c407001105f6194800482f70c9c0024177864a00120b2c32300090586190800482bf0c7c002415d863a00120acc31b0009055e18c800482a70c5c002412585d60002091c2e9000103fe173800081e30b8c00040ed85be0022074c1a5000903960d1800481c3068400240bf833e001205ec19d000902ee0cd80048173066400240b7832e001205ac195000902ce0c980048163058400040af817e0012056c0bd0009029605d8004811302e40024087816e0012042c0b50009020e0598004810302c4002407d815e001203dc0ad000901e6044800080ef021c0004075810a0002039c083000101c6040800080df01f4002406d80f60012035c0790009013e03b8004806f01d4002403380e60012016c071000900ae0368004805300b4000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d005e002801b000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x12ce2598b56826304c4703479b826238123ccc4b316b10fce1f98af68e9f1d3c583479784061b2c4cf47918fce268a3c6c24b13ee093a3c2c17301d209323c1cd0106fa340a394cc390e5230ea3c0cd51109a354a3bfc89d13351db644285d910d21f0419345eb867e0cec43445c98d92086c19a852b800a0ca226acc7505ae31ca25ccc47187230ec506435b86b6268a256c88110f6268c1968356894b12944d2443193460d7c4e6835a883b25544ac89a7060210ea202c301099e10ea1efc9990212273408243cf8b1a15221e4c5330fc90b5e16b876d13350ec62c685fe871b267c333849086db05e433841f5877a21344d3411386da2692086c3430a55038e680838d1a05002e1e4877f07620f3c2058b9507be12e4256800b03ea101420e8b7516c62ddc5908431021a2c8c5908b6516c62bcc57a80e30b922662086cafb161e044c5918b2116ca2d8c5818b05021a17ac4cd4113963a2c2c58d8b31168a044c5ad44ad895a2cac26a811d168112e626a811d09722d145ae800b16ed1dfe0e18bbe87932f4c5e8877f17820f245e1477f88162e4427484ff09bb070c5de440b89ba1dfc2598b5d081612e45a3477f96e612cc5ab8b4d169e2dc45b289ef16c512ce2058b43168210c4206c3ed164d102e1f684ad16590fb6259877f0f02102c206877d07d91e061f98af88eff1d3c584477d934a1dfc3be899b1592151c563477f933e2b240328ac68efb2b1c0318ac88ef732040038c828ef332ec0028cbc8eef332419f8cca8eeb360c44f8d80897f37842458de2826304c470184bf1c0104c609889ac8ee738841d38e22898738a40048e2a897312b459884c30e9e101458644ad89721dcc1f984ac8ee71d3c58543f395e60fcc4cc809b15e91dc613a824b012e024c4d3887f13311dbe333875d0e3d1da661c828f18751d6e4d680a912691d3e581859116091ce65b18b650c5e18a419a455d8cce1d742ae41f1935a24d443487c1015107b64cf81ed016a07c2399c34b06511cc64d18885134614e43df87e48e5f26b436047038a6a1a6a37dc65d0d5d1be66e384691b911bd62b4855e88c7371c2318dc88de7269c416421d843a26da372c9ad12691b7603d808104911a5634a899c8db7183419a46c7844a089c192448d93460d7c2038443087605ec24646c1929e22a449f448d817e0ca2241c483091a26da35fc9df04991ace139816f049d1ab61ca83290082042a355c4c904ee092a354c489082a10ea22ec45d08be0ca2353c0cd019e0c92352c9a506da0dc44ea88a513351a8e3f587f306690cfe4d5833f13491a7e28583588d1f209c4d3468d84ea0ca2340c099020119de6e388fb1b9119d642b8859066919ce4378a4510e119c612489d90499122e24589aa8cdf0cfc23f44918d52267a18cc9a3134e0c6441383050921148e16981ab0a45018e03189a48c6718c431989b88cdb15a42ef46698d9e1b4c4dc4657933e269430084a30bca0d9c0f68157006b02d419440318f7e0c9a014c9ab006200a401a84f309ea22744d18999110a169c43645d98f7e21a22c7c5ad10d104c67008e030bb2255c4d34029804e0094019858f026a266c09889e10051195642a8851066917c644285f086d70dac4d245a39142168a329cbef1809192661c8279187519164218a3b107904d609a899a8c871d942c386ed0b3519064ce86b50cf6192434b463f8cc21c5a2b0c5610ac518f623789b68a3f267c0fb89fb0a3d04de4cd82d3026d18ee341864d0c8d168e3b785a28897128c225463992ca146447546239be20e3c6f946219b8e372448389090669187e3a382cb0af518764cd861b85b204da30cc1371335185e44e85208c2b1d943b48436814f266c4f08130809f24e452d893e805316442c7804f003a005c01480250022003405345f59a4a34e21aecd8d06ba363a189ce0d0be9029e18980a6862b266c169813086270c4c05584a9062918064d284a306d50e461c88e168beb0e4470a45f189e613d42d3886c8a5b19ec331852c8b4725fc4c745a18c0a28d430342df933a1a5416f869285c70b8c4ce458f9356163c01a89a300621682173c5a30abd0b8e17382e30d2117be4d284a306d9163e2c789ad09de26aa2ccc96f0b31163e0188999133600d44d18343134a0fec1ff89ab09de22144c2886d0b5a163a2f6c5b3130621b22f3c9ab0bcb267c251851e8bc71adc35d89b888c3371c2308dc88bb338042688e028b9b214c4dc43919c220e4470945cb8cce239a2ddc7650b3516864cc84f309ea22142d388a310d9167e37886ef064d167628c89348b37259c2ccc6670e2d165e2a4896906061c7416d833481531bb437583268033006405441f783ee267a2cac6a9149e1aaa2c9c6ed0a310c4e1b7855b0f4e0c4a2c7c96910e21efc19386eb0a3224d22bdc7530a4d0a8615083348aef26743498a4f0d2115d621f8a15088115464cc87470aa115c648e854c8a2314444d3456b8f161f922b1c6ed0b5a157a2aec6e912ce1c5a2adc9a506de285c1b5436f86de26922acc6e91359139e1c884e68aaf0b4c15645558f121f922a8c999110a16cc2ef454f8b22029a2a6c40f08fd0cae197832b0649152e21d8443017e1174194430390720c0c41f454992d21c5a296c3490dc2192c323452992aa24da293c223055914963d288388a47282c15645219082) (ReplayFast.packedGroup 6 0x140e6ce8d790a051f6e6aa8d668fb334b46a347d59a5a35023becd071a3910ce2198cf08ef73374678477799ba33da280c5010eed1de661f8c528ee730fc62c463b8ae230a231bcc131851188e6098c2e89f313e460241c383862f822e4cbc717c1138e0e18bda89ab2f1c5ed44ab89561dec68444ab88661de46794433886612ac27184d5194910ce2198cde8957172425587df18d517262be87dd18a915f62bc87db188115e62b887d9185515c62b887d5182915c627c877d180d13e627084f917e113860e184e117b9070e25f81c3179100be007800d06860174195802e8ac315c44d5440187fe1002274c6c3042e1722173c567068e1b8c2c482e689bf0d1c2be856089af0d2445986ef0c7512a6453857885bb262431b406985ba01a2110c4a90441014625480508617137c18543ed87da13a2214c3ed16a610a43b98b6a897f0fb426b862316a904c625f81308fcb12fc3f247e38fc61f92408cdc51ba9203e6e18dd4901b37146e9480b9b86374a404cda31b69201e6d18db2900b35c428348039a9a358a400cd4f1ac11ffe6a68d608ffb349469d47fb99fa344a3fcccff1a291fde27e8ce8883f317c20f47f598c2107a3f9cc3718951fbe61a8c4a8fd730dc62647e9981a307a005c00b17f913fe0058bfa89d32d4c26b43ed89d20fb459444e9964a2cfa261ce190985137670c8e1c8197032c5f2449581962f8a005c0cb00162f9a205c4951795032e3f484dd09fe13a4065840b17251fa624a8bce8fcf12545e644c39c36130a1c8ce0f072104c66ff81308fcb37f4098479b9bf61e6a25fcddf097d1f8e6ee84be8e9f376c3a747759bb21d3a283cd7f0a0d14166be850486bb35ec1ae87751b0d0d761ae8d928ef733bc3bcc43319b513f665584fc89f732a427d44e5994e13923bbcca309c510ce26a87770ef232842198cb08ef31de465f47778eee333220fcc71083d136663784d8895f31b4257450198d212aa26ac7df0a021dec63384d518ed1dee3bd8c848fbf31443eecc3d0fb7309c3eccc110fab300c3becbed09f32f64270c1c31789135e5b4842883871dcc0e184f909c22e2c5b384d68387070c5db477396a2188e5928b3a87e72ae41f94509956e0fca261c50909861dcc71344c3898638ba284c5090c461dcc7124623898638b225fc6231bde12fc6f346238c4637da3a7c74f1bda12fc6f2474f8c4637d2283c5070eea362a283c35d1b2d141628287751b1114161ae8d948a07140c3ba8d848a070d746c844fd89fa140c2198cb88a071de466344fd8eee335227dc4fb09fa10cc65b44fd8ef2331227dc77719a5139627284fb086632d227dc779198513963bb8cd089c7138c2728433196513963bc8cc089c71ddc667441f883e138c26a8c7e89c71dec64644d98a0e136426a8c7c89b31dec64544af8a0a12bc26a8c7a895f1dec64444ab8a0612ac26a8c7889571dec6434495892a13f40658b8f09c912560e18bba885310a427d84e309b22e32214c1c317710fce257874f07e612ac21484950ef914ee29d804713311f4e6f484a51bd51c0e6bb8d750e0635d41f18d768e0722044d343ff914a266c1ff89a48acb12f4269893a82c70d240de818902c50fae1f089a707d620aa2afc3470aca157a37dc99f0d6a1bea37ac99d0d721c0a045c3470186028c045441d92a21072360c3470de91afe139816f0d7e1aca336c6c11359062e1a481bb0316058a2d1c9990b5619b2004c0090b451f461a382e68af71d1c2bd4563868e158a3e6c32d1349102616684088f970acc29347c990d2290c43840a7814e04d2296c8b70a5903061a580c08d5f1abc4cf46b18d62267a34dc69b13390eae1d589a68f0f00043c3438f871e24aa082c1051331177e2ef89988bbb17744cc45e18bc226623e3c82d134d1f1641589a68aa7000c2a947c38fd2268a3dec34902c50ea61d489a6875b0eb44d343af875e269a1d9c3b3134d19e61a78678821304244cc410182022662081c1031331041e083899886af0d5c4d14647868600ba1aac3551345069e1a781a689630e3c25841ef83de267a0f0c1e11339076e0ed899c80ff000c03f41d783ae26720eec1dd1339077e0ef899c88ff11fc4d542e18692191a003c00705c10da61b489a486bf0d7c4d1435986b2268a34bc69713391a46348899c8d331a644ce47bb8fc6268a349c69313391ee63f289a2874f0e9c4c5437186e226923dbc36713491ed649c89ac8f6700244c74799926a26b2303c93f1359181649d89ac8c0724dc4d6412f825e266a096c12d133517fe302899a8a7f0d1c2af44db8bfe266a259c60713351036301899a8093267435d89130d2d011e0248047134614fc4ce40cb89b6032c5b68b6f16ca2d8c08e84b301962db408e8b6316ca2dbc309899b169e2d4c59e840d1642037c59144b39332050c4cd8b4d16a62cf420682359642170c59140cb8f3212cc5a78b4d046a12cc5a687b30f32032c2068b3f164a12bc3a783f3095610a43be8495156e273c55c47b389662d343cc899916722cf4065840c846b2cdc59e82350819032e59080cb16451ec66a886551aa507660ec899c8f5f0ce419e832481b726b44b386e90dc9035e06d80d706491eb64338a6310d91eae5f486bd17d51ea620b8324826704cc4cd4449933e1ad422447a180da0ca23cec9ab143e11fa3bec77d1595))) (q (ReplayFast.packedGroup 6 0x27ae15d824693d316cc4f3c88510d1278e030865693c30f844e149dd871226da4ecc0470aed275e0208328939f0c9c28c87a50f7e1e1a4e6c0610bdd272616c841a8d4b269408983710d4a27543d685bf133515464cc85390aa11f0e454896512810c6e21b807d0259099e3e1826706360cd24e3c9670f31271608080850205085e5f48beb042e086c19446db8c161b6a4e1c9a30602121c1ab49c183b202ec0ed440d9336103451c84b2937f091c05e824a937b268c17d835e937704fc0a089b691f71d84426406580ca2692459c4f509de180a402c48708091f9e052808504891f4e4ce8175007a06cc0ec459d935a259c2ce44f9823a12fc4928b4c878b1e541ff83c510e1138e3e98bd5133223ec59c84e3133e194c49484f888171f4c5eb899f133a2f0c474840b17be2fca381c7031009140e45987030a050d76381835c8afb1f4c3f34501915e1402272c8af09c90fce3e983f30afa316227dc8af09f51fde45787f6892b1f4c24a49b58fa6102a0e1c3f30fa6070a065c7d3019510ce1f987d3115e10ca31dc7d307e618ea2bcc7d307e615e2255c3f30fa622bc2558d1c93670fcc3e984e293630fcc3e9857d18a51fa63e983f309f113863e983f309c112fe3e983f3097d04763e983f3023915c63e983f30ae230ba3f1c00b0fd1142628487e28263142409847e58a121f923a7c5090e9d1dd62848774901322cc40448079166201a282c7030a09141e3818d730a0d16be4598d9e8b5722cc6d043078b5616bc1934305860a0c1c4d3418d831a1ef24d7c2cd0f95265e2dc8866837f0ca422e82ff087900de0ec803703bd06ee0dd81bf06491a3e4d383270f121a3a298c52f0a62267424489969353280c23f49a1933a0adc4cbc1b503b1265608389cb0209245e4a7891682c3058419441f7933a1a6c524869483df07bc50081f69053267402282bb1051264e01d81008fa321fc3e8499198720a3461d498f934e026426783a8931b26b437489690f31262e4b386670e3d26265b2861316c525e627984f510d925de1f987d309c2194c27c87ab17ad25d643f85b110d125ce15b81b50559258e1bb8379136d256e3e0895990f621a24abc9990206276408349539356123c0d7847e927f024c13a824e8d03266402283e10d01233626788cc927b0b2c156493b8f0633d449cccd719c11b3e5f488e90d9e2672498cd0b1a1a1e0c66b877a902314246e0890110221f943ba84ff87221e6c1898938863f1c645298716863b0c7418f88ee80171f4c27f893b17aa22e4498800a9277125400548b991d22f02459c9ab1b3210646cd47d3970e05e45c445098fa626aa1f9c8b307e614ec28448b3933a22cc1f988fb133214f428448b39346142402583f2915f22bc4d388b88e0735dc6ba893b0e0622cc4d1493b87c6266249cce1f098524c620580ca925f16e42c3853e925b031c0d98892925716f42a2810c92531eac5e14611933a00e4244817503b1014e0d986108053014c0148646924f0f6c1f289b68a47031c291492596ca050c5b1491d80be269244ac5b90b7a0c9a449c05d0c2300e4323425d8bfe097426d460f8c1e18444dc47d18ae61a3a3c8c5870fa10c5e3c883170f710f8e449889507c6268a449c893134d16562ca899e92330394194491791521ed246dc96511b5244e1c18328921f12044db490d8d6a0cd2485c9690b1a20e2480cdcf1ba211846db8dba919b0264466421197d208445f5442998721cac61d43ed8f562f5c26a411d87da047421448fd808e14e408048fb8a12011c1f948f99a1623d66708cf491db2fa43668bea80670414019810091d32fa41018bea91b7143c32285210f46160c19a48d99b5636ea184c9a7060a26441844265933e0e34333826491af2fa43648bea91ab30b4469cc0f182d0b964cf865b0e3e0b9435848cd82ea091a465cc390e5a30ea33acd510cea354a464c17508810b6e38e82db0e2d231e114822b0649231605080c091872fa43618bea917332741838c9e916735d41f38d76915f32741828c9e88b7161441f82a90e39116622d8458915b210c13f883884cb0994358465f8e4a197a0adcb6516c605540ad8328914f0b8419348a39146266a452c20f0961228e169812c913f35246ae48919aba35b2445c1f50651116622c89b68a470adc29148878e4e0cd243ec67b0cfe0c9a43acc1718590a864cd858d107e0c0c15085fe90cb159c29f42678f72099c3e1485d9336182c2c185fe90b726642b9874d0bbd2166333858d12de1c5a42bc747109121464d1848f008a0d5a32fc65f0e3d21363a188498cfa1cfa416c4bb10592116378883b021a167a2c0c5810c161822344c99d091e05d434481b903b11a264ce848f02ea0bdc42081d88d0f1a243438326908306c4192483b8d0a1a0c193410d8a660432268c4d10976181241bc3250d8e058a418c8f711f20cd204ec09d133120be260882d89a2180a068c33301a220823d4c4150f511a064cc82bb0d0120ae4d1803d104520a64ce849302ea075c4ff81d8904f07ec0ff8328904b02641d5482393460c042498356904300ec0e2864687cf0f9c44889a6903f22c445983268f2b1e5444083e3134d1e5644389a285e30bbc17888e6860b0c143ca89a2902f0a341224109933204244ed8102902b121c196847e9027025408247df9b5236f23eecda91b71) (q (ReplayFast.packedGroup 6 0x91a572c4d312a2091a20cc41913552b8e4b7858b10711b465f486d117d509ee425827b107d2b6e44e8ada95c31d94333872295bf22545294abf9b8e37244848abe9227340468180e312252b7651586ef14452b6e44a83270f8221ba519c2d70a911a6634d8a330d312b663a0874913712b5e3ca887b10a11ade35b86bb0a252b56002833491f7260c36f88fa95a7021453e4ad18126042a290c50f14b616142904acf84e60932566c24d04920af404d85de918b02fc22148a78126231233dc54513bd19360cd819f0cf6193433088a69597269428585ee93ff260c4ff490f9306243a138c27704e226da564c34f0a1515fe0508a7e8abf15fc2af49d5934a0dc44ea81128dc31b843718326958f34043518d028c9f193c3928ac58d6a19e2561c9a5094e01843db4ac1933204ec53e4a3b87d228ea332c0870f0a0ca2315c66505c11896312862b0c41202663282bd18c5032e40480cb140e2f7a065c0cb17ed281e5f48beb17ae281c5ea4abf9b8e241c6e448a7903e229a076c24701da092255ec2ff08710b2613782c9064d2aee04c82bb048e2826504824491df129424d88ee95730f545074ab7935a22a44574ab59346121c17b8356912706e44494201934a01841fd87b683fb08040fe89b695670ca4346809715630214052807b01812abe5e185c9133a2fcc5fa88e917aa13523c3c7890f0d197e4b386d90cbe221c38f471d85ae0b2c38e45cd8f023562032c84f0b99018e03280631335296e28783350f46210a52cc1730871277e4cf87650719093e12689df049d283644e8866941730e41448c3a927b253c45747f389e626aa3f5c7f30fd630e461d8c31141a308a491c83310cd239e43d8872915f26b43018a590c0d201e27a89aa8fe3070449e418b82da062a381cd011a061e0c3f889a28b571c0c2d545078a0e16aa272c507100d12be25784e4892b12545fb480981962fe22d5c5ab101113f62d58db089f713ec45784fd19d51d4e27d8ce68b8713ec67245059ade14122d4c0df0b52266a160c0df0b86266a15ec2bd133a0b043a989988b83037c2e0899a8ab7156c4734367934a23bc47589230f4e0d9a32bca0b0cad28ae52d8a2a945326b411789c6926f28a44d54825934e133c412492b8cfe24aa449c0c51125245e48b89ac904326b44a788a9126d205640a89aa88cb0cdc41044639b8e37242318464920f11cc48341ef83de267a029c0cf00a526a64d489aa88a3026c22846cf8d9e2faa2e4c57d0b912ab62b485638b16158a555c87f0b4e21b2409c81313312aa63028aa789ea26aa552c99b014204ca551c9650c0d29b64cd82d314d92a864aa8604953f25a43024a9d8dbe180a201c94f135901a60348402953716cc54cc75d0dd2215a3c9c79313452a5e4d68965122d2a566b685049527017c3234a91856a0abc4db4a8f8a7214ec1ab48f791ee1e8c4754a8d80ba04d24a0c95512812a2e159824a92831b644a04a899336016c09b4a8790fe21b2542c0d501b20c924e9c99b0266274c09a438b8e06201a1c3c387071626da52fc4e10fd2194c4748bd48a8f297c3c089a680cb01942a3899e950722744364a8190fe21b253fc99b0266275430c407b80f602041254a7d9332024c1ef45af9ab20d762d78d6906b929ee1968a630bd5084e5f4821317d5184e0a38613133529e64cd80610629029604480af0495021604280a50495243635c890c94ef1d7c39f491d87fe247444e8314918b008400f80170d1a231252fcd510786354a0adc021003e2d945b1815b028e26644c4899a9123021452f47db912214121c5cd010716340a1c3cd031a020e1c4d2438b87162692281c7db0a0529c64f480318f8200c2537cda71b5529b6030812e94d701844cf4a5f814a09224e8c99f038228b20f0c99d03c227440ef4629828618a44cc4a4b8e3a292c38d46d78b5a159c36b8a5e932b26544cc4a6982ee0ca2043c247010e0932533cc230e5229966168c4289f3266459c84f893cf373c3ba45b58b6a279a531c87b1345298601f81ff83fe078a520c8711482219a3e8c9550fa123161ca88c48d1b09cc346451b9332031c28d42db84ba0b6c15045498b161bb42a44a5f8b1614fa523c1c9001a0cdc01d8a46921f16fc5294485890a243a25ccc490972308c6164a5d90f6256c2ec832694a722743d646ab84461aaa2d0c5a11335293e4b2866c949b0ffc3d64a4981b2191a523c3250d4e191a522c42911960cd2232c465136d17864cc88850a721782521c87f10d118f66e38dc90df218f2508c99d056e076a1adc9a306b628441ac4a3f9346121c34f49f981860314192490788e20ca448389f894770f744db4a3980de0ca251bc79510d928c62d58dae945f26740d889fc945b128c20d4a2b8bb221a43e0859e9453128c40a4a2788e20ca2511c5c70b8a0c9a4edc9a705fe276a4f2c12d13ca04ba510c591107125064b48940943f0cb44d2403583be00dc01a49db934e0ecc4ed83ac94370bfc1944a178ebe1c5a50ac0610c01283e3ca886891e323c452688ea93c7267c4f18a0b934a267c02c84a306d601bc2f24a01891210ea04ec057014d026e04d809c93fb267424789fc91cf0dac1b784a50f4e239a4ffc6e912ce25024fec04503b11a7e4d1832d0d3d27ee0b6824693f3000c19a49f593460c0424649ef8f4a1e1a4f6c0611335) (ReplayFast.packedGroup 6 0x125459d40cb81962cea26ccc5d09b12cd65fa8b3496472d9c4ce4b17962e268a4f6c9a507fe22744f6836a91f716fc47d493d927a26b2526c3fb149900be062802e88af05e422b42c9815e2c8a0d9c243059100f60d9803c8dcf11ac23683948b331b9c2c5875d0b3102764cd813d0139022e046808a91ff23fc6e44bb980ae052c21b4a178b1a285a5dbcd5d1a7a35225dac395086d26c6051812c8a0326c42804b8788da11ac1944613970e371a097c99b0c2604ba038c071049125ae3ae86d50e7d1d8e4b587629767310c3b947db9a961f6a257cd3d1a890fce1f984ae97630c6c2854baf8b5a16c41934bad934a142c194830d06dd272e32986228c2f073c30b431f92de16343b28667063d07760ef89cb03b9102e2058b34955f2abc59a4b3d9a1a2cf25d5c72918852ea65a7811c96f7142c1b048f991f22dea4f9cb6502962d8a27bc44313e610f201ec0d90079053e5b1814d829a053a278c4f709e2180c4aa89ac858b0b141934ba7869e244a3bcc7790a011cce6e38dc90c4211cc2388732974b1ce42194ba388e2110a5c8c4fd1b7d012e02585de8ef31fb43bc4971966e2f0c5c88653000a25c25d0ccd913462694676878316b5241e4848906973f2f0c4ce8b9d933e2f5c4748b8e973733d45084527859a149a533ca670c92310a593c99d008a2c9a5ccc34f06512e5e62d84d894d301bc5344b9597e62cd25c9c8d714892e4659b89991786267432980df11861ce24dec37513792d5e4638b4089d313a45f54a119a162cf2507c04514210d5e5ab8a0f06ad2e3e26a8652971b08c41198324879b0ffc1e68672971721ec3e44b899a6235124d7c0c7135d2e1e5b48dc893e309244f8824a970b194c60c47ed8ca618da381cd011a061c0c3f689b8961f2c3c3be4b8399c633d25c0c637147d2dfe6a28b7d9a162dee59e8d30870734041c18d02926324c459e41e1933a0ac40d581e096f32d0c0028a448d872fa45f5821706961b0a533cc1914cd1f4e4ce82b10fa52cae002873894cf308c5338c2d16552dde6a285ae96eb315c2574b73810209425b8c653183230b25b7cb371332266c5a689890c75053e0a789b696db021c5b44b6b91f22cf25b4c47108e60ca25b3c6b50ca21a5a232c05b018a1192017c03b005d2d864df86ac886710cc255877d16bf1e0c66b4b5d870e2d6e3bd877c96b31e244f74617834a143c2c1861696af268c1eb835693cb27944cd4a9d935a255454e4b558bc60e625a9c395014d1d8e3b187b292bb25743034b51845a28a23dec16d0f790b8633082e096971e8c3224b4797aa2d1c4cf48f999da26944d18cd90f0623e25a4c87f0bbd2d1e4d98b4684d709ac19344ff8e9e13fa2c4c58910712d1e329892901bd24c667689a519c633d449847918ad21e42361c6c30d920cd25a2c2bd0e8e2cb25a1cc39051a30ea5a0c1690f792cfe1a58334830f061c0d3490582ea297a347c88f0d1d23fe47f890513712c766998d448f370b1c4db43138f360c4a437c5a7113a21ba584c89d1555297e269894f0875019e031806692e32c7458440df963a037c52f481192e22042271c0df163a138a4bbcb1d01be25da3becd190ef90fce06f8b1d07e51ff668c87fc8beb34642fa41c381be070a219c0df163a10ca31dc0df163a18ea2bcc0df163a15e24d9c0df136526c606f8b1d13611fa606f8b1d0fd1138606f84e0823b037c08e4653963a194a2b8cb1d01be15c23f1cb1d0fc5002e58e800b181a30821c8c97107210c4e4b88312967b34646904b3b963a302a59acb1d18112cce68c8d22910f134c25e86028e4b1c94443403d807a00ba097c0a1025d2cc60ba84bd087505fe0bf87bc89572c7468c80df19da12aa27fc9710fca13fa597c64918452cb64ce816f03c203841264b2b988a303c31b4b29850a26da3b9c773095d2c9e24981d8964b05b45734b2382fa03a419440ad815a01b453443559346124c1aa4b21935a2a824b8ce0912e2382a25ccc330971285650a89a4963f1a1c3b0873e905b12ec4d684d3105a29d4302428d851a0a241944b1d97fe08bc600443f888627dc21f4b1b8d1a1e321f3c3e713452c66049878c962f010c1bd835a962b010c34f4b13946236fa588c04b06ad21061f08b0a837306e44204b0f8ef628fe3bc85008a77268c1948041147d012e29d804b133921ae2d888850f8221aa586c30106bd2c2e02083609613037c3d5899d042e056c52f44f982ea13e249fc413097a232227cc2bb127d12fe06f899b169e2494270416382da058a11ac0df097e13e206fcb21164608d406f899a960f170c67c48c989122322141c50b0506258a582c4ef13552c0e0b98248897f12fc08e8989169d2c063d489a895ff13bc4d5492b8f8224aa57ec4cf091205d457687a9088121663b288588fa30c1418087d08a970ca417f854a95e7266409e8af295f712bc6218c5690130b5c4c545278562149a3e8c7d1134d0ece0b5843a81130eac04483b2895f202425745019012140226cc80909b11fd640487f4883f202420f4433901210ca255c80909552be64b486d90f31183e4a1860e95ef169c442887295eb134c3034af3933200fc0844af19356103c577c48908fd14a64d685289147266c03088a295db05d415888c70122091a575c9ad13061e62574c17308be1102469cc4709721ca44694ae7899e)))) (q (q (ReplayFast.packedGroup 6 0x3c2213c8ed0da20cd2141caed05050e0e030877e81c728445ed838301c62d0c51f442196662bea1fcc33f065a298c33943f58d721a5a1f7cad90d350f363d3820082c7058c30043c9903620f218ac50f16960cd2184c96309060d7a068c4ef01a20cfc19d832d134626b44c189590b8e1714374859c84cf26b436f89830a5108264d686df037b255430141958d1a2ac4194416393460b7c5ee412f92ca1b92091c22502c503be4d6894f103d035e4d686e9153d034627789ad060a128c0ca80ef01a226643a3812305fa0c041048419084e10ac54e89650dca08bc06b812301a226642798b0881af266c03082d901ae16cc43f8a8701e627b41bd868d0492026c2ef87c70a2a14d4097850e81af266c16c8061082e0bdc1fd80d7037a04b405187a90c8e0d1450a420981de070449b41c584120ca2091c4ef130626b2068c0ef032a13bc4d684a312ca048c26d82fd14260bdc1338419082e109c210842b0c0e1b941178c030ce209d4346850b00b22294068899b08ca27e41ca81c50649099e25180ef142626a20e2c0a30c390346251822f0ce21a3402c8c0304ea142c60989650c8a2064068808d048e0afc0c0822f180609d4285827706d60fd41fc830881a3071419280d117a600a20c0c5bf1505048e4c189ac81e3223418a40ef89de26b44d1898701de10644b286e50dde1bc40c080ef09de261c20b8419135a2594372822f0c0e134c54e8123134606542518c0304ce13bc4d680ef0832261c4b286e50de21bbc07889a284cf266c03089f9079a2d4a0c0c99909e629c2078c5bf113a03c2077c987134613bc4d680ef13321d1c44785390b4625942798a710dde22dc37240f387fe0fec2f640f18062239a077c9a3032a13bc4d6830509460f244cd806105b2259443d80ef13360b6403084a307f6279407887b70b2206f43d38bbb107a212c13340ef93620f344f280f10f6e28542c880a3038a1e9c0c08bbb08fe20f421a884b106e031432380a701ea03cc07783ee879b21ec4c389ad149a0f342e385c50f7e14642cf86e489b726b436f8aa08793261c4d184f31809081610289b6874f0d745bf8d58874b06bc5784373935a293a18ac97d12960e9a185c9a30f820f22184c9b704e20ae41254287817e09120cac4ef135a128c374896915d610640ca81c11029065627788e1133601844d689830946268c43d8287055613bc4d689690dd22bac25188e11336018418489830c0a134c590841905a60c5415384ed1352302409f8141086a06542424287933216cc54c81c105560b4c52689790bce07b418d8373147227b20cac2870ce106060ca81808613268c27788e1133626b43748983149a171c2e2859c83030e940c0830b0611099e4cd8061060a268c43d84db01920b4c0968c090b220d3c41e883910c6099a470c9ad12d21ba4575889d142e23844854ac995da0912078c0f10f6d04be0978ac895df06bc5774c05913a16fc3d641c5838a30125ddc48b08fd2bb614582870651295e6eb877491fb06140fc43f18e321c6c52b43ef9346266408288fd072a2bb43dd430b87de0c2c1f8477d97761df20a9c15302be044a558c0931561136e3d387b68467018c03084da846308c411987ae98271e9c0894c118f4e2b2a606c1730651299660b8a6516e90fb62e48b9507da2cd2605c51913dd2ed64cd81ed176930264cd837317692d4e4cd8b5306e7054c0af83728aff266c09d857e980f054c0af8368928314644a0836d0c55300e1398c029363054c0af89d4837b266c0e281bd064a035c4d84c05837a0c92601c1730ce1034602f80d08c07181453a8602980326b445480da970f310c26c428d8e562b54146414f96ca2d8c0a5815b170e053a5e7c5c3179d2fde11a8bf697ff02941944b21935a260c59044a5894a26aa5fec999167212fa5fdcd0f0ff92dbe59b899913362d345b7898917f328fc39485008c77140431d8729147d2fde2e48b9497eb26741588bf4941f283c4ce467b8cf6267a3c9c7930f712ea65d484d497eb05d40ef4bf391962fc64c884e897df244c1a58ac693432674244817513412fb62c6883e973726946768783173525b644d896d0ece1eca4b8c99b169e25c25f3c48902ea133c222481f903e22ba522ca450987000c5a143918722130a5f2c8b7116a288a0a7c14f16c92f8e3b9872893bf08f412989de97c33564282442988521ce25d3c75319f128f65d38ac6858b1f043df82c48e4328f43904b4183622d02576c34f0d4527fe4a789fe92e3308c6078bd517862cdc11a84d5133225c44cf463396ca18cc5b1497192e218dc5764bdd8d461eea5edcced134a338c5de8cf519ae1e0c5084bd993820ca25e9c5c115052bb651f842913222bb45b28b630e72052c0028b4297a3047426a4bcf99f22f366878b3a979734f43ea4bc9898202641254bc799ae2ef22b4c56914e127fe45489fe978b015c03f4a67981e305c3118a66977f352c6ae421997d208645f54bbd8eee2cf45ddcced0ef514066078579147e2cbc280428385060a044b14b33987230ec3b48b2895db2f0c4ce8a3f0a02232c274c4e917d1291e009800d15d91e1e3df87868c9b068c375864c83171044114818a8feb00440078a4689f71fd427d441f883e13ea3fbc7f50fed137620f87f687230e4426e47fd96661ff25b3cb331a6d2cee5998d34892b) (q (ReplayFast.packedGroup 6 0xbe435441f585fe07d41d442db815225a416d4a3792ca20e21e9c3d3146d12de11784b694ab25945518a550f312d1615988c705592c46335866713a12bbe1ae8ac99796356a25bc4b70f310436342810c940b0b0439d82ac92ef1654252847e9057280c4d7446b8c4a1e1a13bc27708d50cde4d18337105511ae23584e6919b0aec46641fb933a05c40fd81dc8e3308d45a342a9899e2d2a06fc97701be267213fc2a904fe1c624ffc99b0b4e22742d04565897a15944d6463593460cb4588453d95422e3a24ac49517d2032c4da8bc3178228145f54143933626640a18634843f267c4ce86bd043d01364cc89a30a7a0132184c32d06111fa64ff89a48f1f1e3c07947938fd21e4a0ddc01103751a6e0cd869a95071d145a249ef8fd22a0a473c8e71355038e07189a492b70684605495392b626aa455c8ab13dd0e9624e83a492372bbc4d543f986760fe242bc5a510ad1d8e4908762809f013c4d6472d867e2b22390c95313551876390871e8bf70b5c2fd40f1923603c2091c41702450a361ff861c844f1cb4146408b844e022a449c33d1125222e4458d5087db0fb45574aa3954626b249ac9ad12ca24d260fc01d002e071260ac023003e071248cc4411232077a1b8c371005a1eda332c17505622d443324c0982ea124c2024be397c626b25f6c487080d2f9e24389a897c702a42ce45058a0a35646ad87811a521f525eec8a9154515a62b489ac97b70d3c3d8460f9292183a5a3cb4715392f4e53987988c07180c4d6484392ca210a135c2d104d52eae26782f9128113fe6e58df909fd02460488227048d12ce0f484b2957b2da455e832888bb103c194845d05fe2f9a445cd530a8e222a259c99b0db60cd42c184b2971f0ac458b8ab2951f06bc4ce4919806e24623a3c99d0e8e2a3c3494b8d934e0c044124b7f814a1ab2100c9a50676128c1004b5393360fec030831a9697025c1244b15891e0d6a586c2f9087926364c689ac8d030b042d98680941f26742478a0e95ef26b44c1898d81ae29cc4c647b58dbe25443da4ac98f4e1eda537c9a3090e2c32408cdf909fa0dcc53788109563142c14189f1812e27c2550c22305621afa54fc3ff07f6290254ecbd5133e26745e087ab171d27ae30c84370b220ffc4b4883883df27ac12280e1016e07ba260c22d098226fa4f7c78b13dd10a631d8429147d24be376892e8a3b26b436c89670a392a1e3c08d2894cf2eac5334a838f262dd2531c9910389293e04d80990aa1288651086189473356c1ae4a1d80c2191a4ffc9d506d6015c02e8329061a0c924f5c0b3017607ba4f0c89d0a492776285855a938f268c247801700362c521bfc37f04e1120e3d784828307060c26d495389460cb44a9497d89120eca4adc4a315dd1f0e4a887c291cf128c473494182ea1aa2483c4ef13550cae192832b037706ec54948ff982e30cc46948e781a22bbc4ce48e1933a12240ba8827035e0772462c4ef1551061e22e83290d1a061a41dc4c715911e4e11a857d17be2e5460c8571175603ca3c7c57917c51e1e47f8dc683bb07744ce4773811a218a329c2ff104d18ae4cd8b4f124a26ca308c40f08ba23222b0c49d0ac10da64d28369143a0dba1f7c99d0cfa178c1f74217871212c2108c89d17d907165f48beb042e26743d5899f042207122fdc5910bf604b22b7c9ad0dd2271a2b4c6e90f310fce4cd806105a6293421b43c9935a259457542df933a0aec308426993c2268a0bdcb391332266c5a789250a0103ce11a857d17be2e5426a865314ce303c2bc83f3165e1dca068c0f3130e034453d4163934624543c940d1930e034420c841301b503460798339067a261c19d85c50b8e058c28c85bf07f20ffc2d9899901b62e34374888713fe266c03085c1065a268c19f80d109462d6441d8a230c5625040bc843d14f203a41ca817b02ba0da20b1c4ef135903ce27780f3130e0822079c4ef130e03cc20c80da81e7128c4c384ef0fe60b7c1e48999135a09a44cd806110fe03cc0b189a3090e128c4d443c98946261c27787f304d2266c03082df05a60f244d1848713510f264d689651336256c43d8a4d14561edc4f28603025e1e9c2c883c90a7d058e4cc887f0e8e15442b485390bc215bc0b189a8895b05cc22f843c85bf13bc4c382df0832036a16fc2df090e128c4d442df8b8e171427789ad130e268c28c812f0b3e1e943c34269930e1fcc6028b0901a226642df84ef113a21b44d1848708620dec1ba84ad007623843468269082a1ea4363808d05661e32134c7f3130e30144d18487094626a20b1c48b090e122416f869504d20cd43c78162913300c457b4669913219a2452cc030329215e3b08856911b05cc05c843890c705d44f5483796660dfc142412f935a146409745698d0615a240fc907087d191e4cd84370c8e0e5240dc87b00621f2240cc46708d626ea04fc99b072a0ca404f8a7e902f02e421e80bb016607e23bfc8c50875191e3238a148173039405c81f88d371464315428982e60a24122467386d6191e0ab87b68ad326642b485508c8b0c0c392461d8f4e1eda2f6c0c50c8d179e04988168bbf227412e45a38bea1ffa29ac3ff07f6219a28ac03110d10a0e1ba837b0505097612e82a0870b1a341c2827089b706bc41381f88907224c1924285987230ec3b48b43050a0e144ee40f18e92) (ReplayFast.packedGroup 6 0x32c60e8a510fee23fc60784b9183216fc4cf8b9f0e8629dc0db88d3126d311e4d688fb133a01144d589a0973b308c3948c40909b04ec04a810a8d3716344b78ae08d07138c4d6884d133a28944cf89a51356070427189ad11a624da325c6d5033e1a0c325869a944b260c331c7430daa057c29689830dd2259c5118663116a1e62426c4e30daa0acc51289ad13062e743ae89ab036a316c4d38681109a223a5cec4e3144a011436a82b3134a0aac02989b50196267c5eb88e903560b4c5ef8b9514a230743fb84b918322e7408e8b4f18b6269c1f080990402042c08d8c47065a26aa623c9e31355289627789aa90a30bf421844e380a626d40658c4f09ba294454783ed023a2d3441589aa80a72694029832d1355014e5e188510afa032c005805309c626945e08c47134a014c5e08a250e42234a623ca251359138e4cf8c4d183a1fac3fb88ff0972303c60c8c47130623ec54d84e2988f26ac27789ac960b2a6c59c4a51801630743f548d38dd22c9a066cc1d1862234a029c8510afa032c0058bc1178626940298c4f09ba2a3c3f58c1d189a26ac0d58223056e0b2c15680cd0e421ea2428c9a500a604745a68a51135621444d28b05135a2f044d58af5023a08d459c8b4f008a2f0c62389831531311e4cf80d1134e0f8444e85f113852146623849517aa04745a680c717820b4c27984f515ea08d459c8b4f113a17c45848c3710a2269c17a8b4498bf0e540854c47989e1374557c0c7151e0b343e54a51978206d44d54053865e311c5578c47065e29440068c4f019e014c01e899f00c6266c2df8c5e955f13742be80cb001600343f58c1d155e033c6264c47823a2d3402e87f513552fe624a8c0f0016306c3f54a8f9846002c3f787eb0e52303c60d4a518afa032c005800d17820fb460e87eb0fee12e40678a9d183128ce528899c944f134c25e804e8f8f034454747bb805a0ca22bcc57917f11a8e35187ba8d5322142d988688d331a644ce43e793320f7c1f381048cc713bc4d544838d52120a26bc66309ad09ee13d87c6944318e4513843c8ca70d2c3094437988e26921d9c0a7146610da0eec43707fe28820d4c1cf034a14820b5c99d02d606a41d9865303b914ae0ad89f30a561ce263ac0e90ce131ce0fd839498e3059448c45cd8fb217320b2c165087531be06889a698db0f0c1d44c6b8042005c159868d0126088c3c64c699336031c166857e98cf266c063809c97b3267417d848f17b131962c6889d10712b2669487d91591318e39d8a2a967b23a44cf4ae781322b9a016c02d00da029a170c3270c960b823bdcb3d19da1dea630ca3f171b307c3688b788cc3269c1f08b8c831f267c03084a7031d0f3e3b28661079d317e4cd889d07611e4637687908f6b25943da4a5194a21a5a0fec3bb076a07f24c9c99901320f84159899298bb01842f246b385761aca62dc9ad04ce29d45904c598a3226b262bc96918ab02a43cc4c5389ea0e42628c253047a0e624e8c99f00c227420ddcced134a096c3fd8b5f0b8500e611582290d4e0c943d78039037524161c0837e8f8b150c2a946f3934e1bcc3e2830512092b460d58556840304ec5684157934a080419d83fb00c2055c30045818eca16022edc9ab113a0fb411a8b370ba6176c4bc4c4d933e2f543d58bc8989723fc5cb4a25935628943904a2d835e28b22c7c8850b1d02f64ce816f017a093238cc7190c6d2f6e535899a8ff32f6c44544e3969e266c4cc892509c507de4ce852f03ed096e3fc8ced19f1096612c825b0259311e03084a30f6d1eee18287ba89ab08d426a49c99356123c23f418f933e063c4e44b9982b627cc5cc873897932f7c5ca4af5823a08d45a787138b4e2ce2388c7110e261242228c09904962f2457a429985321142424c8a907911ad62678c0282bf1d7442440ad815a0e540af83a883a71ad41cc404982f2074c0244b4996922662621c6bd13392fb65f689a2988330c46234c3f93e62de2327c65b0c9d2e0638c8b808763266c3b283b09487260c5214c3d80c60dba59fc6d1167d17a643f85730bd1159e2b3892e986f1e5443641df9306283205ec0bd01c2077a4e3ca5513591afe4d186bf091e271c4de8328986b26941888ac28837106c4cf4a6b8cce29ac58845df93361d7c2c685de9867163444e83028837129c20d46cd923e144a101c2030d9a2672617c327006222aa615cd510772354a536c50b061e044a03dc07b010a29b20f0c023003e26740b7882703c130a64d28ced12261fea377c9ad0dde0f22593c419079100de0ba8036959f05cc567488f933a05d45934555911e1552613c4d3097a180a595c15b11da2cac0e2420b841626da612c0af075130864d183e1008a208a605c9a7098a0efc1d441ff8a322952021c04303fd05fe043891882cf059c0bf418d82da063258bc9a3091e0cb458b4ba385fe2e8a170c87d05c11536243854c94a32944348471f8042008c4d2832d0a160c3c24d89d484fb1c7c13e8716979705e40ba8576971f26ac19f847f093626920b1c53302c52d2e26984bd0c0504360cc803102192d1e4cf85430d720e624f1c9e31349033e067803b037527862c6896f13c117fe4cd858d113a1d7c2df85fe967f23b459f81c494ef1ba453b46e78dce26ea3d8c7b10006222a260c5190791128604c84c08933126425089b68d53))) (q (q (ReplayFast.packedGroup 6 0x1f2a324c5e3123e1ac21aec64915f50a1e143835c96630c041b04b0588320f222a5cae90a950c565a3831483f7267424481fa9607056c0e243cb867e0ffc1e58866878f0cfc3ca83c710d123ee5ce8c0f11fd1b861558a7884c73384370425f80c623ea096c25f04c604b2530c2bb02ea12240d78a609467267448683350a6e28ca564c5a714a51dde67187768b9b122459845cb92ce172a143c5cd159103a6074828695eb2d6c42a8a3c958f18dc3f6815b09d12b1650182ac95772b1c4d187831349244e48989a4955f186c3c74a9d846a31345e1412982521eda54dc7ab151f2f443f64a7784e62c0a4f8c27513e121265ea884894cf2cfc3f64a558f96186e6768cf487f7266c1fd809c86b7266c0518061072a030c30d41df8b7e077a01bc99d056200da025c9a3090e29bc1ad8795009525f619287a912f921464d1837510a1294625289a8945b15e45ad4225934600c4112832680530724014486f910a21ba514c40f09360cb45f34a13891205d421f84390832134c5514a0f8832254a502c4f3135508d611a8b95166a281c26a49e393360fec4cd89a5133e2d4c4f149fd92ce31524d7c999166e26ba4e8c7510e9626e24e4c9cb15f61a2c4e2c64910c927064cf806105a607b24dec9b50bb615f45e08b4d166e0aec56849af89aa2f041588ad113362d344c489b290ef2e5445c811c90e721dc43949a18fda22e431b496b899e2aea4adca0f017627f2057c0af048923ee030849082c7058c4d14389933e0b4c4e8438380c61652119c38304650dfe1bf83890d190e165cb81ba86ff0dfc1c248d38a1e20f2459c4d50fd919e6395867890cb308c3f646518ca22b1242bc441142610f2347c68f134d047608e8b95166a281c5e848498bb62f7c59a8c4d17862f42417c99d17821eac5fb47fd8b922e145e187ab167a2f02170c7e305c1070e2ed81c28f97344459d47939a222d9a3c7cd110ff91d4e6878b6684b71d4c12d47418ea633ea2e1c5c304b51b862e18cfa89b3311426c468b988a2dd2342cc311891125624a8c1a8d07125460e400b892a002a065c0cb18351a060658c1c8c47032c00540df81be188a31bc0df0c6d172606f8c18846b08d42e4457d846a15f208ec11d0b910c2618489a28ae3315c4d641ff83fe26b2260c4c1135907d60fa89a68acf1e4c3c7455593062a6a294c67d0eaa1d0439f4523945a267a278cc5d133d12de5ee89ac883b21244d642258aaa268a0c6c2250319102e4de89a287db0f5c61b4277898e09da197c22f1409033e19780ce821b066c08643d194aa26b20cec19d12b50e9620c84b684a30e944d541eb8f7e22aa01cc9ab0072106427784f514a90746454851c807326ac01c899f03a2128c4d241d1935600e44cf81c1102a2692066c585107d00e60f58b4d023a15f406581d1151e308c4cd83d107da0adc4d281d10db207ac5a6811d0afa032c5478c231336014c66c88fb1256313c20f8b97019a31340d58985135613bc20e8529134e0f8404c80390db22544459403997560c042678039131e124c0ba830104a2010c164843887db26ac02289a087a326745e088fb07da313c34241d180a633640f5899b135613d40e884f30582294a170c7eb07a1074636c89a503d62d3408e89ab00a6336420584f105c20adc02284f509de13cc4cd8529134e0f840e889c50b4e294a0e8c9ab03d62d3408e805319b2102c27882e1091e0adc0228a030a46159c0f5805319b226ac5a6811d081613c4170848f056e280c02289c109ea13bc29489a703a20384111809904a220ba2b3c16f03c5148e27a84ef0a52269c1f0832d05c2123c022850b06c20c02278c4f3121e266a035c9c500d62f645bd440b935613cc0f5840b133510764d58419091e241c28c86e30c0605d420e440b9356014c66c84f5116a22dc44a8a5285c3313c2be80cb17820fb4528841f172e102c54e82cb03821f2a0f5c9ab03d60b8427885c70b8a1462278c68309ea07ac3a186df02bd07ae278846505a6014c66c868305c213cc27a8a030a4615f40658419018e313c557841f172e20ac61180cd07da2f041598b45008a2b4424783310482078c0f589c889e3014c66c868305c213cc27a8a030a4615f45ea84950ace13d4341892511f62d3c27887430cfa13bc27a896b0d02269c4aa80d68acf313c557841f172e313460e882b1739148e08e823515ea2d3c59c892b110a1764370851910ca17f43d644f197aa125408e857d189a29443d58bc1153a102c60c84fb09b2299c582857087a3312c20f42e185c2260c4d584ef14a90b86341805319b20b8434589af1846313c1598683018e15f40658aaf083e2e5c06683ed189a2f042ab8523130a28a2170c235167204745a786d915ea159c495888505c226142ec83d109e21982345ca0313551a1620f80cd172d1a0e4ce8045135626822b3c235167204742b38b4e8bb704742be44e3934e0e4c330440b983a306425c4053934a138c02988d309c6014c4da80cb0016102c34184ef1355102e6078c1b0fd61fdc47f83ed023a08d457a8b4f1672176c20584ef1355102e4d689830dd229dc20588570d0a2f5c5ef89670b3a2e5461984df084d102e4d6898314ee0acc205868b111d234e46984ef1355234e4da80cb169a04741f68a510fee307447f8c0f1336311c4d6898313362d3408e83ed136a) (ReplayFast.packedGroup 6 0x1e0440085af10211f1e6d587c690230e2c40844ff89fe26cc57d89a18a3e30fa4caca951b4e20042d784e50261255e3ea838b152a28e409846d59b8e2afc211852384ea0aa2214c99d0daa30220e5c4290396148a480cacf156523f620784cf09aa26cc5e0815b13e612242a54841966e266442087ec8827373c209456f915215ba473cc0f166e13dc60b8c2d1332239c0e781e9119623f2473cc0f09ee305c6168bd509aa267c2748ac711cd23f639c8c3691cf159c61f8bb29083230c31b8ac703d21ce2416cc0f17aa267c5d98bf10acd209e3f688cb147d20366d68c5488bb06d415884cf091202f40da82b102ea00dc043845c8ff326142b880a914e612f23e9c9f30a3e1fe23e3cc5509fa315a0ecc4ff03b2306449480de8f3b1ce431b4785857a15da3acc9d1179507661ae84fe804f133c4ce848902ea2eac0da82b1148e00dc0ec80270f522bf4463843b0f0a021c50d41319b4e36ac62a89010eea0c4c0988c528dab267424384cf0fa6291c3d4464b8fae2f2a2e6c58b1495148e6078a3f187e15e227fcc23185a2bec5f989c889ef15f454e44db935a2be225ec9ad12d22aa225dc9ad12d21812209ca3109fd0156169805487f70dec42043f98626314a1e5c969188d0e5e44f8391152a20321b4cbe917d6084c0e2820d02b90d6e4ab8a7d13ad0a8e063855684cf279c11a423189de26aa0fdcbc914c906be3ac876b137106263f68b03134105ae44a87ac82bb0ed41dd89b6826f269c18083e11895023e04789ab026e22744d283f902ba26ac04789a501a2267409b889d07f22cd20aec2670832239a09bc08f130e08244d5808f134a03444cd899d188a12243e3898703f601842518413166a29ec1fc82c107fe12f42e68a61057605d41188c07065231cc0498b7313a503264cd80c907f5023e04789ab120a104c5fb408f826e26744d2808f135606bc24484a30cde057427789aa82bb26b43ce81de811f057409b899d134e31144d2899b00c226ac0d7848903f6128c44989870cde023c4cd82d900c20d54050857f13ca2932047c189072e26b41e886df116a22dc507879d0c4a20b451183cb02d62ae40474189934a04dc4ce89ab035e07ec0ae835b1336128c16c806109b606243d7895282bb04dc4ce89a50daa25bc0ae85bf063e1d7c2c68a17046619ac4d582a30a45057609b86d5133a269c62289a506aa266c03084bb130620b44d581af091207ec251866f12a61e7431284ef079222dc45a8a23149a2ae4047816b02761b82047c339134e1ebc4fc808f132a0e5405682ff06d2057427b44bb95fe26b21cbc9a709762674010864b02d60e5a325c9a705fe2e520fec1fd13b5110e41388fd065104de63c86df026e24144d54137826e31e44c189ab0382269425187f3180a20544d1413798f21b7c4c189a7188a110c41689a5135624144d1832d090e21444cd8061134e0c041f0877f13ea0e5404a82ab026d110e63c89a71306311436f882d1336269403089ab09462414512864b03820aac16984eb138213cc27784ed079222d45118a4d07e61eb45da8c4908f2110a63dcd3d18b9316e4008bbf09ca316a62bc50918ad31e64d584ef1359279e45c8bc884172afc4f342058416000c1024137826e0ea20e1c11d1172070a09bc083026d2036589880c98ef34c462e413182622f9e4078a3108c236da1dccdab17cd08166a88d5311160f041dc820498bb200c6a2838b0fde316e4058a950a122c4c62bc391101b373c3ba83128fbb1f746e644fd89fa203262ac4fd1b8128c6518880c97cf28c46e04b579a96357a401cd4910051fbe6a48d5e8c47188c3f747e38fc61fba3f5c6230fd5002e00587ea96771f8c3f545099bf214223f2cdf90fc90c4e6fc83128a7f026c29f4a13930626b249fc93f14252c160078b5694532cec4d649fd93fa26b2482c41316090dfe482837e80530cf40144411945226aa06fc5c901bd0636208818c819f0034067410d8b8e04325cfcb9f1349172611a85c88347068c0cd80a8972b2f9c4ed41c383862e52439c89710e52cc62fa88008b83124c598457f8b7e17042bf4c4b8a16258c04a8c0a98930ffc3234c45988a26aa623c58b107131163e184ef1359189e60e87f88c4b1c844d18489035e128c33789870d5111ae23586270c4930de31b8bb288870bfc40c84428c572ce43154a6794ce28fa3bccc230ef117fe47686d10bfd18be670861b8c361e4a28fcb650c5e2d8a02ac0550a3d30c661d872b187130860118021122530760d281ad15752b560f481f31575286600b801b12251ed64d688a90f6917fe56a81c486ab268c02283e10602308450c835482ab05542ff4c1b8712266a547c99d178223b4547427d84fa0cd260cc9cb06b92f7e3bd8d3090ef2f7c43b44c5898a10e25fbc6df13591f0e36f89830f85060e0c1832897cf05f427b4bdd9a522f325ecca110f252f3e19f86a893c7269419d89e2973f2e9c3e54b7b9aa20f046a948d38f4e234a5bacce114a9082e6a88d530ff20f041dc820a96cf2e144e54b53869e244a59ec15b122529563a08a549677146406d497d8f062f3a19bc9a306020cdc4be4b359356104c4a94b1592a626921eac79507aa21c246acb15134503ee4ce832503720b7a07bc0f701f61e323ddcc230db22352316c31b0f75189631286210c5a1e1a3e5cbcd1276)) (q (ReplayFast.packedGroup 6 0x28e5a789d7133502166948b7519c2308c5a7899b1aca369c0e58bbd1a6233b44e887d91a7a2d5c4018956805700ac4d684ef135500ae4d5899909e613d401589a7033213bc0cf802c806f259c2698c270b26181a016caad0a320c9c0188b58805726ac27984f5133200ac2d38a52805726944cc84f3110a13d401b802b082e2cdc2be8c0f019613dc47f841909de25943cc8c63189e2e5c17081bb133e305c4cd8a03082a2a14293899d17aa2f0426a86d519da2e9c42087ab139614e411182cd158a0af40cc8d3d08f611f423b8b4f1bae35942678db71b4e199c2b886ed0f7e2d640ce87a5153e34a41828639116600b432986dd18ba05cc5e58d310fc2335c6708cf5028d00b64cd8057005a0daa015ca03134a02f44cc84f309ea066429c803713360b3411184eb140613b427784cf134a267c333819f005613bc27a84f3133206640cf8885166e15f460780cb09ee23fc4cf8555189e2e5c17081bb19da14e43d58b4f133600dc1118dd71aca13ac27684cf1b6e369c4d28bd5094a11d424b896d138621a42ec87ad0eda02a444b8aad0b1614fc69485f5010a0c0460487d70c9610fc5e088e70e961d440a782710f0e159c2bc8c2b038d02164d280371332267c26784f309ea280c11184a5010a0d240b687bd1386095c3b682490dda082a042cd3d092e11d42aa8c4f110a33b44cd82cd1bae13ac27684ef033e270c2ec8a4d0eda02a41a38aad0b1614fc6948a77010a2cdc2be8c0f019613dc47f8b9719ae2c1c4cf87ab169e266c2798d6509d613d427684ef134a305c5ea899917560be45e0843f09aa053c4e586d50af222cc6708bc7064102165428325158a15ec02e82af0bc204b40538145029a057413b402b902a00ac27784f509e626640cc819f13360b3411188851406133c0b687bd02ce098412b82490552093c04d82bd052e158c2ee8a7f139e2f8c0a583050f4a2882015c02b09de26640cc819f0cce22144b285391336122c2448479066e273c3b6803117c6167411283050b522a7c3d287150af618e441e857717960b8c22b843d0cb211cc23884a9028a0a642ee402b88fe19bc3d785b50b1e2a7c05189cf17c600ac18287a5087e18e42378b6908d2021219bc3470b5a1bb42c58a4d0a7e29dc473827506fe1fa20e3cba70f9624c40e34199833606642d8876c8643209c19b420b8b1614fa01bc99909e613d401b85a714a502f64ce8027091205fa01bc967140613d427784cf134a267c01b8b370afa303c06584f711fe1fac611899b169e0b9427d899909e613d40dd8ced12ce267c3338dd709de133c4d285390aaa313c26c8ba7108202f420c8477082a105c1d287990c0e2a1437586ed0eda00c42d889c314822a7c5f189cf123e248444b87a5060a18e41908d3d0986335c4ae87e10eb21b7205ec9a5166e15f460780cb09ee23fc3f58c2313362d3c17284fb133213cc27a81bb133e155462784d919da2e9c42087ab1bae35942758a0309da13bc6db8da717aa34f42618cd70602121c6048815087e2f0424b814f0396338c498861b1006209c1c5889f152a26545898d45101e34cc28484330722232c4c8820a806f26740138175148e1224158803702fe10641d287a9017a021c1a18abd0ae21e94478417f933a0ac40ba84cf08760bfc48c817f012e1f9c14e8245010229fa36ec43916d21b744488087052204ca105c20b0625130e6768b4f133613cc6b284eb09ea13b46db8da7134a303c5ea8b3701c6338430d8803104e0e2c44f8a95132a2c4c6a2880f1a6614241c883130eea373c6e38dc90df2053c238890908e626cc38c8bef09862d6a413cdb71b4e35446a985470f02215455f8d2918ed18be071862e833f067c375859c89b3303c59b84f7182e308c61684d8898728fc2618826938716c42d685830b960c9a480cba11a651b563d589c9189e1552325c64b1009168615e89008b0716c44e94575963a2652211cb69099e15d45d18c0c81db371c31e842301d905160a28bb906510cde698889f1a8a26520eac5830b4102460ba84cf066e270c0ea80908ca7194c36a417f933a05d40bf4147828e2f1a4ebc1cb13a1051e5088b3d0af105164cd8147154902164cd82cd154a0514548808493a716b428c49d1981e2cdc4cc8b5b089e2b541a78a0b1749268651687d489b31a2c26c87c681c7338407145cb8f4a172a4aec32d00ae0dec2ad40e399da33d40714939928a2572473c2490f1a0af45e542b5856a258a1e7c6eb079d113e6078b5b184228644898b43089d20b65ea882d133d22ce5e687cb184228645a18afa8f8f2f54459899e895720042d7838b0f8d038e6078b37133228440718ad50e321ce40ad8b52889f056c2554447888e113c2204827981e1ccc3108c1f104d21065fd8aaf0f0624e20e5cc0f166e13543f681cb133120b65ad8c2114322b543618b4308662d945b1815b0c5228f227fc99f181e2d3c4ce8c2317aa2cdc5e184d509fe266c27b8c17185a26645d988411196147c4164841933e303c5e1899d17aa2cdc26a884109ee305c6168bb31322239a27fc7ed1252210226ccc0f166e13dc60b8c23185a2f544cf84ff13310b966078b3709ee305c616857d019623fc4cc8b8709b2268438c427d85ca09f24e2cb87138a1362459c99d17821eac45941c79a62316a0c6c1c7031920463ec8b57152a) (ReplayFast.packedGroup 6 0x5141e985b10eb60bbc29288430e2a1c2440e87bb187634a445981468293259c3cc8d651b6e269c6938a810f022f342d88c5b0eb634c42928b6b0e2a1c243dd8c3b15f5051e57d88f918f505161808487065a29bc184850b08da2962038c99b150a07044d284a3090e0cb4169806111460c6c300850b050605cc05c8439068a0cac5a880708123134c4574037805602144ce89990122266c16989a312ce269403089ab140a128c58881c109ea22140cc802d033e00dc4d380bd10d2163c5208a9f0b062f8c4e7859d063629e45a882ed060a0cbc475814508fa11dc4f680dd00da05cc36e414589da07044d284a305a6018440b80dd08f2108c21f814908d211bc54840dd93da19cc3d040bd934a266c27a819f134622140e084a305a614e4030833f0f7e00c44fe85ad09be10644bc8a4d07e62eec4f6831b0ce601b4194834f0d46205a048c99b01ba26644d188850b52036406a802b05a602144b389a500c226ac2518b1103821ea427a8297054a25e427684eb149a21a42ec81990bd61edc337872d005a2f8c01b80a9017a27b424089a70a7e2c94123878d150a10d41bf883d024a0eb438d83c103222ca2042c4ef135500ae01589ad09de26aa015c02b09e626aa015c0851332261458489a7133200ac4cf81450122313c2aa40918056268c4cc80850b4e261444e89a707a6283419f8d65012105164d18429135504c620582230a7904b64d18301080e26146b28da713ea184c25a8c7a8123267c3d589a50056268c3c18d2919da336459b857d181e032c27b88ff172e2c1c5e680e30fee1fec2fa89a70602305c5ea8da7133226ac6eb8411090e13bc5378bed014618d46db837d168604b426789a30602303c4e48afb09aa30b45e08c2312820242096cb6b1a6231ec399860d0d721f12042c0851355038e06587ea8147268c243832d05fa0dd41af40858056269404289a3082102164cc808509e6269450189870056268c243832d09de267c05189a70b66290c54080e30dd205144828a5081c716cc4cf85990dd21d7454c80d71452262c5fa89451296314417586cb0a25028e4cc89a308521552042c02b134626942088131189e280c27a84ef169e266c4b281470832105420b86071272375c542894b010a149c4ce8bc1166e15f460780cb09ee23fc3f5802b19b21fdc5cb85c3182e267c3d58bd509aa27246708741155e34f43c084f31aca280c27a89a3090e13bc4cc8145123e24845b586330c3615e444f8ba10ae9021609884ef12ca13d40a384190c0e134c6eb83a51b6e34f43c084f3166e15f460780cb09ee23fc3f5802b19b21fdc6278b970b8635945a7899b1346369c4d28bd5133e308c26c8ce10e822abc676808501c61ffc44f812d07162a546a28b131a6234cc4078d270a1210a418083910f560c4c05187751782373c0ba82b1162e24fc5b68dc8828f13cc098802b028e266427789a3090e13d450189a5065a29440a2c99f155a199c4b681450b6225d4540823d04a6225c24887110d5e1d5c30189451296178c289899d0f2e2fd20a3c99f0056268c4d28d3d02621e042798b370afa303c06584f711fe1fac66c87f7189e2e5c2e18d6509ea13bc5a7899b17aa308c26c8ce10e822abc5cd8ced010a227c6eb812d1a8a24046988d3312e2349c3d58c091782028a0a2c5190b962f8a098c145081e266c20b8415150a267c01589a3134e10a43d58b370afa303c06584f711fe1fac66c87f7189e2e5c2e18d290bea13cc50184f509de305c5ea81470a4e2f0426a89c916ea04c20a3c02b028a103c27a84ef13362cdc2be8c0f019613dc47f87eb19b21fdc6278b970b8634a42fa84f3169e13645ba8130828b00ac4d189a50822269c01589a3166e15f460780cb09ee23fc6278b971a52336460b899f08521eac5ea8c09178213544e48b750fd61fdc2e185f509e613d427781319a7a35945b58d311a8a2d5c6eb812d904e265205ec58b0b3900ae01589aa814f338444f8cf5152a28445c484aa810b2d3c4cd8c2305ca33b458384d90c5d00ae27984f5005626642d38a52805713cc015840f140613d44cc899b010a26742448b8f13d216d429389990056280c20784f3010a26742448b8f09ea13bc4d28027134e27a46278d27169e266c6b28c0f166e308c27f82e512e2338c52a857d019613dc47f87eb09f6096c2fa899d1786369c6eb841119ae2f1c698881119da20b2013c99d0912280c013817e810b266427984ef010a13d40cc802d935a067c0164085810a00ac0c689a50936280c4d384cf014e02f457840a79332267c6078b3709ee305c279808509de26b45ea8b4f0056266c4d388fd0daa26942088cd719c2375c5e08d290afa032c47f87eb0f56272c4e284fb110a13d40dd85f519da2e7c0c68d3d099e088c29c8d65081e126c27584ed0aaa313c053801b003e008c0b98ae9095a2b3c0c3848b08f20c1415e86bd0aee0cdc3dc82c50d2902f652387ae814f33d466b8da710060e2c5a7899b166e26640a38d311a8a2d5c54a89950262151c3e98a3912262682042cb4f1336308c1728b370afa303c06584f711fe1fac27d899909e613bc4d6899f0aaa313c26c825b0f5600ac4d28a0309ea2f542088cd719c21d0455780850332067c01640858822335c6eb840f0936269c2678085178205d42448af1148e2eac2238b050f5d))))) (q (q (q (ReplayFast.packedGroup 6 0x28d422443799a522df21bbc725066a196c39142e59a7a0b9214cc57d03121a0414c8b9716ea227c05e8d511aa6151c5be88550bfe14043bb437196ce2712076cbc119b233b45eb899f01da23d45be80c11a8a2e842d785011aa2151c1b4419f981e076407640dd87fe03720cdc9ad0336067a133c57d04ce13da1afc8490bb621da1a2cdd10fc90cde6e88a56865737443a743219b9e1f9218dcdcf14ad0c466d68dba85df36ac3ef42ed9bae1422175cbfb10050b963c7880285c717d440142c597f61ffa15ac78f0ffd0abe3c788008533172425c4297970a12e213bc77b0f2509c63bd8d3284af284469941cb83962dba0ecc25703b100de01b89ac805b006c01640a3814614ea130c9391359095e0c487fc84a706245eb89b30ffa267c4e588b901bd09364f683d282df0a0c558816f0499070e0e18998843b14ac4d9421997d22fac10c821c84a326b44a1895f0c0d09262a283b0844b26b44aa86d90975085e22e899c84171b0c31d41c38a5e216a0c4c1c309ed010e0218005031107e64d685830a39074669e8d5316ed061e4d681870f31071e4d68969154e2f4c25e41ab8ade26b2027c9ad12ca22a44a7804e831b06642b8418b934624543c58730830f29cc30240e3954e038c0c58999030e009c4d689a3033207ac3fc418b89e626aa028cc2100a1061e07189990dae268c5028aa7030b06640ff417f8cce307438187570cbd05762e48c2c829b26b44a881d0829716bc54380c082931b7c3a285a505ce2c7a0a2c5850e4e292a096c5fd0b75044e24b84811351038e27789aa81831f6457740bd895e2d5a055c6e910b101ee4cd889d10b901be4c8814880db2f044ce8cd7134610cc5ad8c1511da2fba02ccc0f1782308c31b899d18c2140202ac4f31355014650c8aed070d010e5e08b3713322a3c3ce40378b3e04ba013c037004e2694208402d803e008c221402b855e0ad2013ca051332009c4d1802b154e0664016402b89de26aa013c037134a10440288a051332268c0138043029a26ac4cc85b3130600ac4d2899b149a269402c86e100da2f3c3004027934626640a68c4f166e15f460780cb0056010c4cd89f3169e070c47f8b971a52286467680e319ae13743fd85f5006e35944d189a500b2006c4d384a708c2369c4cc89ab1bae103c0e084ef154e009c27684eb0a7202ac000831106722eac1b881130ac203b469e8a4d00de066403d85ad00aa0c9c32087b0815726944cd84ef189e15f460780cb13e62d3c0e188ff172e0b4c50c8ced01c613743fd85f50316133c2538461150a00a419288c71a7a291c56280ed055e01ec6a88d5318560f0422c89b7090a083c10b4043808600dc20889a4814f26945368328810b25a4108407b973e029a028c9ad09de26aa026c09705160efc0604043940a2664021814d1345010e4d28043006e1042021c0370056268c02189ad1336269c26789a5133226ac502840f154e009c02683ff153e293443582c10179013601589a5135607044cd82d3006e062c0308051044608ac15287af11460c6c1288c350a9e231c055804d14910146015899b05a6269403084cf00a201ec14b831a80a3268c4cc89a5006e103c0138539110a00ac0e0899b05a6062c03084cf094e152c2458479186a19cc21b8a8506521e9c451818502e612b42c881f9060a03843dc8acd10c228da026c0510099010e27789aa806f28145538999006e2c24015808502ea051424989a5006e26644d38301099e302421c8419099e05d415884930356010c55385a7029a283444e833f0cca0f4c2054085940a0212076cc0f178208d460b899d01be13840a54085978200ac4d28145010a26b45538999006e169c4b389891b6e2cdc44e814d15022834436833f07c626ac076848709461ba448289a881db26943c18d2919da33642be8c0f019608d447f8c4f172e2c1c5e680e30fee1fec2fa89a7099e0c044d68aa71356375c24384a30382028c5378bed13522d0c1bc837709da13ac20c8417082a0e943cc80ed1a622dac57d80d50f762d341658061150a2b144468a910a16025c60540ed899e35944d68da718f604b404b80ec829b169c5538a5282972bec4c88c0f13922bec0a4c8cb0bfd051e50c8626828b281455389a3006e2b244cc4091981e2d3c08e8c17185a266c59b809115f61a2c0028b4313e618da06cc2b115a10356607811d182e138406f89c915f6084c5994037806e26b427789aa8123047460b8b37133230b457d868b18621e72042c4ef135500f66098838806f00dc015803d0dd226644d28a0513562414312407189de26aa01ec037133626940158071007a0ac44d58721082e105454288c715a101c601580370562266c0388ad1130a08a411589a513561ebc5078b5080e326944cd80d901aa26642d489a3110a00ac4d584a309121ea427a89a90bd500de03886e9006e02144d2802b079210644d581c1126d01c64d280370f0633b459b857d181e032c5a78bc1023a313c17087fb11fe2e5c015899b05a602144b38db71b4e26644d58dd7140a0cb424384a31aca26a427a84ed09d6106420b841501222a1403883ff153e0fdc69e879916a21bb43758ac500620abc66c863d160e2fec0a481450a8e056c4c887ff01be0e2c57d880b16d614243a98396828b18f44b387990dda1bac0188aa3012236dc67689a51b4e) (q (ReplayFast.packedGroup 6 0x1ca4072899d0a5a1e0c5ea8bc1136a1eac5e4868307c2313c01c8d65020e249467687fb029a05fc03c899f01ca26742968107105626aa0a6cc23173a21645cb8b4f02e211e457d81db029a2e0c31d8b39154e06120a6cd3d1b6e05346d389670db226ac0a88bd90c260b941bc854707162a545898be705da314c189833711b216bc6a28b7d1a52255446241db99da34f40a68da71356336431a88f5035a2f6430982e506f2151c1c58a9516262f9c1768c5306260cdc46c85af1a8a095c5be8ba11a5218ec4aa8225167207e44bd897f0e9a11ac2f441ad960e23d40a841718e5211e457d8ced174d041e0bf89670db201e44cf899b0eca22742c681ad13c2225412e4095812a204c08382bd13b1054669e8bd906f20b9419041378ba215da081c99d12221aec34b40e5896a26ac55389a501ca031c160899b0205039604f89ab134a0cb427584ed02fe13bc55384ad036a123c15b84b501ca22a41e84103813e0cb402283e114a6208a035c1db065a01ac08140e5808a0f8407285c1003e025409b81510215039618085c10a1605c40f1821501ca13144b144b582fe269c4d584ef154e06f436c44b39a4e2f344d382af16fa09043c087da895b2a9c25644af85fa0d82256c9ab02fe1b6427781bc895701743fa437b933a2f0454d41f3943e29420bfc17f1355051609e814482ff13bc4d6414580820dec5e2409f813e269c553822509de26aa060cbd10851027e55389a300f2267c0f9809f121e1b7c57f89650f8626ac1e48603164e22dc45a84d31446269406082b7036a0514634815d03e6027c03c899f154e198a0aec48902ea31c446441458b321dbc3ae86870dfa1cfa060c1f3013e1b7c57f8aa70c06251c4a68079133e268c1e488b7116a288c3d6899d0cfa1d0c35b87050d31027e4d18aa70956027c4d5899b105626944d18aa70956027c4cd8185018e01e44cf8bd503e6313c4928cd7169e212422184dd086623ec5cb85c30e52308c59c815d15f6098c1128d2916ea03044d583d1115206d44b286d90c0a224c36c8bab0dfe20245a240c192ca1b64302894d1346061459c82251a52051461183d11152369c04f8b4f19ae35944ce8bc10f5618ec3bb83b105ca02f41c58a9508c203044d286ff13161d9c0bf877c895713bc4d543f58582294c4cd437787ea26720b5c89d02d5057627b8bd5133e26cc0ae41f3935a13bc4d5415d82ba24a45b841ad83e6073c0d6876506ed12a64b48c3287eb14dc1fa44939056266a241c4f708fe2122237c99f0cce1b643b2869b113a16542a1846e88ff2ce44378b4e82ff2b5455d817f1206193a23cc84917aa267c4ce8bc10f562f445b84321952a09064d5838b062108c66a2824080f308c44d686d900f2269c4aa8967155109064d587ef064107f62a689aa80f3269403c89a31356121c11884a3065a2a9c1ae83d080f326ac03c899b0462281427a809f94a616f404f40b18f7e225204fca530b7207fa047c765131501e64d5808f105608c44d581c100f211fc4d240798482023c4d189ab08f208c44d686d909ea089425e84d309b625a406382d312e60e9427984eb09da0adc0cd88b5030a2b7c57989a5018e0b4c4d581c1094627041c484f112a602c43d7807903fa027a23cc2311356070423c847f134911e623c89a488ff26ac2518815154e106426d41fb978226d44ce889f06f235446a9854711ea21542ff81fa88f308c44d6847909b6106436c89690c0a26ac12083890cd6018425189a3133a031c16981c1011e0acc37f87010e0a2b1430e871b045208ac2c585fb0f5e07fc5268bbb0a66090c349447989ea26aa230c9ab08b20ee46db8461065506f64d681bc88ef2ebc2c7876c848326ac047882b0481061636b81848483269411889ad12ca1b640a680c705a626ac0e0808f08ee0f4430184d1083224dc4d182b3158a08c44d686d9135608ac37f87010e0a0904114898b09061a74350869888ef13d44d54475935a24ac321859c88e70ec405e8d45152a141c22c85af02962dec5ae4471979a33b4583446f92d21c343224207840e0ca2236c9ab134e11b44d6896512aa11bc4ce81c309ea2aa437181fe88df26b44aa8965133215cc4d582b109ea2aa455186f70dc614642c18b4902ea14c2236c4ef135511a62438a510cf506e66e38dc90c4211cc0dc432197c20c820dcc0e313560cb44cc834b0ada142c02541678f5206e40b3435d883226a2190c4e506232c4c518832085df0ee41778310843b2cdc4cc8afb06ba282c10e445d9332169c4d5887f12f10fe66108ad50846299a1a2c423147d070e4cc887f03850cae27e832186360c841fc43118622203c1a2832b072111665c8880f05da11641c8400992c2002222cc31308930c6c19b844911b10cae189832b1b9611243ee445795f62e342144455952a2c4c18d44498cee369a005c4390015111e24a800a88871a0c005443984ce1a0a219c35f0d050dae5d8836a88532d9c1aec35d10ca1a2a20dc99f00c22b0c22a841a8847308450c8b42882734f42094379913e02f43c083788827095c05e8d450a090f8e44d8762834b069425943c1966e2f5c133899904a62cac5b341c38b62070a021cbd7166e2f0426a8043133d0926124899a85df36dc1778461082507564cd860b03a90ec63bb8bde855f1e04157439788c236dc46c43878df6) (ReplayFast.packedGroup 6 0x281c0578419009502be4d48127015e198466b8da7135a359467689a51a7a269c04c82b31a52303c24a844707b6249c599863d0d56308c4b48c410fee1fec2d180ed053a0a9c6278b9708e207ec54a82411b6e066c28c88e302d6162c41c899b07fe106a057c3ab075e10d40578368824f13bc2b840ed934e133c04c8ae70f1a10d40c983ac80df13bc4d684ef115215c2025c4ef0ae1010e2798043113a26642d3886d0642009c11484ef09d613b44d684b71286266443c8889004e22a44b285a7134e01bc4d284a30382012a037c9a50946009c07181c117d22fac474899d0da61eac106821305a601841c4866b060e049c08d83f7031e26dc02681af042209fc2ff4043864235940838c0f140e125459b826711fe009c60f8c15111623a45e084d501c626641148d29134e07045f48beb133a1eac22382030426266c5a782d30a560f0403784fb09de13ac27689ad12ca22a44d281bb09461e0c03083890cd60c1c1fb8d3d031e2ccc2d18c23031a06ac0218cd9189e2ecc0768299152a141c0fec1c108b236dc24e81fc8643038c19689a4845308a401384ef06e508a619084ef04510c8627789ac845323a44ce86d117d62fa4101822912d21482114c229038223a44ce889d13360a8c06889a4862b25a418a422991d2267460a822f045208ac4b48605129625144d284a30f5e0a9414e833707fe0c8450e899a866f2fa45f588e9133a25a436882030a410c865f58be9114219a218fc6e912d21812151c2b305450c560548604809725bc474899d13362274619804b084d0c1e4d287ab0ce6106c47b8b3e831f0cb425181c111d226743d580610712063c33588f7084e2cfc1ba89ed182622b20c6c9ad133222a40f5818c85cb303c17242f9913a150c2c6860882c32c1c459409f8b1a027a019c3af006602940b042e796ea2f342118bb285cb2df41fc814c83ab146446e8588834b20c448683350cba19e205fc2d10c7d01ee05f817310ad012e4d580e313320d2c03d81a503aa22b416b806300950a4e4d689690ad109664d1832d091e04c20f7c11d10ea2bec5d98c4f0c6e260c5388b3883c30b042df8ac481c326b437489691306061a05bc98301c2267c3748969054e078415381ef115202da0f7c027007223320f0c99d0aaa266404c8039056612844df84d30c0902de4d586e912d213bc57540b3816e02cc12240e1820e03844d541078072002a070c4a301c2266c0f084ef0556041c04c898301c2266c03086e9099e0f2457b841902e6201416989a3149a27942c881ef0aba096435a41e19332038c0e081e10aaa27020f7c2b303dd041e37485c50b8e1302070c0e1004e002c2c680e31356128c4cc85a50ebe1ba41a789690382107411984cf045a2a0c22681070562267433e829303d9041e596867d1382041a070c03901320acc26782a7137d02ee05d80e080a7268c66c878300a61fea15fc8c713f60c92142c83707020a12060c11d133e2f543d580c0856f22141f34201818e080215ac0cb11fe31045318bc884ef00e446682f9118d09764c98033118e2b4c19440e181c20912107c2230fe1081e1148b2480df303c5c3806f138907fe60785db0196212447f8bd5133e26745e087ab17a20dc20ebc23510ea00e460741cf8c461fac3948c0f0195070e4ce848f008a075a0dcc093027604120c2c9a516ea0cb466b414f85ae1d7456240bf817e31d2013c00b004d052604c82bf099a092a072c20f040d002e00589a48113160c4d6400b935613bc005404b83da3042005c0e31356121c4d6832d133209743e8899f08da133c025899b169a262417385a7113a2a9c4e381ff07a6106445488b706861014604889902da267424681c30cfe02241c9800a809726b412e846d133e26640718aa7138e106445488b518122674025887d0dad012e4d580e3090e0cb44d68aa7138e0d7424f841900d626643e888a9087e13ac0a784f304ba11b4604899d03e6002c5a780e48017012c4d6825d08da038c4d58487138e22a420c840502f22664604899d0e9a267c37a8b3717aa2f043d58c4f13de2cdc02589ad04ba2f5421c846d01c6271c454841918122f0426a84f7133e26743d582970016313c5cb84fb04b635944cc874d1b4e160c2088db70f0606146768cd9037206b2025c04b133626b436f89651332260c57588b5056a05244cf41a59332073c0d2404b84ee038c18089ab090e26b436f89990e8a259419682ab099e260c3da89c70c0a106445b88b5056a0d7438386ff18121dfc183899f0ede26740a482cd0aa2012c1ba836506c618b215ac9ab01c610640e0893684ef26b436f89651642269a12ec9ab0946038c1968aa7090e0d744e34225913a117210dc99d05760114344421586360e5c19b41f9970607e2105cced173d07e65ec8b5f04ed078e162893b0569076e5ea837b133d06f66118b7d17be308456a820a82ff26041f14171954e0e420a6cb8302270ec45af8b7c820f266c2df85de80ff086c03f40e5933e11bc18f409f88b6165a03cc585081101c64cf867d0ec20c52035c113135500e601c84f3135500e60bf80390dbe260c07289ab013e01e44cf817f0072260c331899d091e06d415b895b008a269415583e100d601c40c2835481cb269c48381bc807326ac277809f134a10446db84b513560cb4243830107f601e44cf817f0db2))) (q (ReplayFast.packedGroup 6 0x268c2348a288357260c0ec89a514f61cec2e385c5025d0596463848700720c943d4816d10ae01ec0b283288327013c01340718a8a074c03840ab815607640c985b70e7a1cec09741938ec219f40688b4703262274068867d070e0d3c0ec804f004e00e44b2822303aa289c27981aa83f7009c01c822b0ee506fe26781be83b313bc4d541bd981e076447a8c23037a0b945e141f59a7a1e045bb41e9937e2ffa0f3c9bf16fd07964fc8c5e839b0f3c56d41c584720e320dcc0470a7204220d7c89d13c2225443640a193361d9444e858d13c2225412482da806726fc019403d80c21644050850b13da00f20d5c983121e227415989a310da0fb43b880a282bb009c4ce82bb02b903ce5e08bd5133e2674079855516710256453813b04ea0e841b6809483470cfc3d389d48327227446d418f935a1464551416b8b3e26b20a9c5c50b72124a093c99d133e1eac5e089b5189a2f540608429169e1c4c26a410591ea0b9207fcd3d0f0208c2043c0870799037600b801f00420652066c48902ea0594464409f8a1e09ec19a408f93362d3c4928188810f128c4d24043954e027c02189ab004e13bc1b940818f1a0914269822f0c09010e4d589a50086267c3d5899d036a00e415888d7183e0374043822f045a012c20c80650c0a134c0ba815d01261f9c1228227010208b44d68223045e023c152829d14fd021e2778043133e1eac4ce81b500720ac42798087013e0374397408782ea0b7c07f84d30ee6021c06640ff813e010c4cf87ab133a06d4158888f134621ec4618c1517de335c03e8d271b4e35944d680dd140e00e46078495088e235c33a8c1f0c0a181c63182d1189e137407f887b0f7e1f04135851081ff25645c5826f13362d3c492882b06be308c47f87bb16f22e5c57d85c308e22cc41c580ff147e1c6459c81990b9e1a3a07fcd6507622efc54a80ed0b5e1f646768b5a81db369c23040dd92ca13bc4d640cd8f520572057c9691359027e4d580ed013e26ac0058043134a038c1968027133e1eac4ce82b1134e2fa44b288a9015e08bc06680ff0086267c3d5899d00162694057822f019a009c4548965135606d4071832d091e26641588beb17d21b143658c15069616140e2850b01ba13cc0c6860704a213ac276840b11aa25241ec81cd0a26086412783d3051e102419740ff89d2025c279818d09d613b430384d315ca05bc0e688d481db13bc4d640dd8b0a07a4461899b0db627fa066c4ef135502be01389ab12ca13bc0c3409f8086267c04f87ab00ca269c03e89aa813f269c01c8043133e1eac4ce88cc801324840044065845a01944d6407d813200e44ce82b11756133c1038a4701f501be06383f480cb08bc4b481868087010c4d54055928626b2025c9ad045e1b944b4404380aa10644b78043045e08b43cc40438086012c60a88e9133a01540328be900de266c4b784190452269c04c82b30da22fac10183d5186608446328b3f09e6195449181e103ca079c277847d115e134c0a983a880df13bc16989ad12ca1064057879880cb0ffc44e899b134a031c25188a314f2018403e847d01b901560838229134e010c04c82b3038223a44ce87ab0da22fac5f4820d0426305460f84ef135a01541ff889d1336269416980c70946228c53c838900c2164403e81410cd6259406e8339067a231c5a284eb09da26dc26486ab049603b202ac4ef135a2594474899d0da208a44d3804309de0acc0e0806505a6027c19789ad0c0a134c025805500de031c1ea8099182a0334474899d0f56278a066ca410a3606e41ca85ff03ea0332076c22707e1027e474899d0da21eac021805509de26b4032806f018e0b4c0e089e30f5901be16981c112ca01bc15985bf0bee0cbc415809e80df13cc3d6406597d62fa4474899d008613bc4d6804b00aa0acc36986cf133601bc16085bf041e25a404284a91216109c429884f09e621c444181af00ca09fc47287b280df13cc3d6405589de305402189a301fe08a44d383e10096041c04c82b300aa012c02188e9133a1b445f58be9040603b202ac207099e121c180806f00aa10fc4c78331148205f4353825c81ff0ffc44e899b134a0b4c063806109460cb41b540ed935a22a44b28799015e0b5c16981a313360a844f08894815f0acc0e0832f09e6219a025c22900860cfc025806f934e268c1f0810705662fac5f4820d182a09a426784eb090e0c04537803b131e29a40c880a5077e08ac24c8b0080970cfc60f8c15111634f40838229134e010c04c82b31a5223a44ce87ab140e303c24a844717d62fa4101820d04261f043df89a519da2fbc50284cf09d6359427784ed135a012c06380d30582266c5538a52809701bc6d380af0096121c0768cd707b60e844938b330c7a1aac61180a918821fdc3fd85a301fe26b40838043056608a44d380990d5625a450288e9133a0a2c14785ff0b0a066c38d871d02d62f6a07fca8b048a0a9c2178c4f09ce2e5c23881fb152a09046db819b08a605ac60d40ed808608a44d384eb020e133c04c82b301da269c5f58be9041a0e8c1b48c0b076e1212076c3a905fe03fc21a81c5048e1f9c1228081118e04145648a888097128c4d48419009502be1098beb17d20834474899d0f5608a44d38043134a01bc0e084a309de13b42758107099e28141018c1517de307c44580990566) (q (ReplayFast.packedGroup 6 0xcbc26989a706aa27c44d2850b0946093409842cb8772002c607802713562cdc4cc898904a6037c0c48bc1178621d43d58c2304460ac45b389b317aa13cc16581e1154e22745298a8112f212dc4d3879509a609644d2421d95f630c410e43cf8fda051647a8b071a7a05140a343cd96b609c2164c2c907510f2e2e182630589027e04f89a6828f34f40a342af855e0e3a1e0c50707810e46315899885930b2422242f9934a33b41a240a78c1a0be2016c4a7005a029a0e1c6c90d72267415d81c286f3220443d80a28207040c1f7414786f2051c44f427184e20e421e0cb91101e11240b843bf8b460b8c4458b7514162bea03acc0f10ea01d42148c391876307c46b8226868b268c66c897c83f322cc1714145981e10a447a81f9068a0baa01fc057028a00fc621431b901a0c6a062c0c515190ee627789aa8187030c106406d984601640364105981e21d422b810480db335c6078b5b084601b2176c107181e0bb2060c0c113390ec66118bd5133e23ec6208b9317910ebe4718ae285cf268c2438850842b369c1dc8be7042a05c20eccc0f08520412095c68b11ea2c1c69e82e705ca227c0fa8a9503b104a60958128875b1e045db42c59a7a0b121d3c1750576282443143a581320c041fd8b1a80ff142c1418b18807f00fc09e807e87471e04598409f9a4e027a0aacac102aa29f21cbc9a700fa26aa0ecc3b903b10e466a2814a85d72f641bc42c5858a0bac3c08bdc871f34a469e82e285db2f044ce823509aa0bb20dfcc39132208ec0df4387981e2d0c3468778870b0acc103420d97de1ec41d341378ba604da04ec3ff113a0272061cc31161d02be466822f015e061a03bc9a701320b7c457845109a6309203acbb300861fb2019c9a70132030c03b8075006505a64ce82bb02d228ba0e9c1d3041a1812195c99d036a223a116c38b101608b2176c87508ad08b622a8170806700cc1d541d993560764195418d831a009a025c22d009505c60b881d905d90dfe442851483df07bc4d6406d80da26921bdc3150d7d04c618a813081ab041c06a435b86b6266212cc03904b1072e00581ca85f31d9417c42bf80720afa188c311135501ee03d802684030acc100406f81a601ba0f1c1e31349085e01c821680fb01f401342078072081a048c00b01210dc605586ee86db075449a436b8072291a089c11313490c8619089aa83f307e44d2414d829a26921b4c03918d50d5601c8aa082332d3c08c8b4c866f00e460780cb092a26f45ea430f91fe0b841c240c1978203020cfcbd5133e26cc0cf4171861e05c219acbd7020e2fe218fcbd7020e303c24a40398072002a18ac03900150c4e0058c0f166e15f4065430f83b20c4a027c04f135903ce07989ac816f02dc4d64307862a26b216fc9691359002600489ac85b726144d64085810a26b2168c3cf13590b361e589ac854b1eec4d641df83be26b2150c4d713590a7e2aa89ac833b06744d642998f2226b2147c6f3135909fe1d289ac84fb183c4d6427b93d626b213ac92f135909be4e789ac84d7297c4d6425d95ba26b2125c90f1359091632689ac847b2ab44d642318a9226b2114c90b1359086642289ac8427190c4d642118b3626b2054c0a9135908364af89ac840729d44d641fb916226b20eac8b51359074e4a289ac835b252c4d641ab926626b20c9c6eb1359059637689ac81e31bc44d640db915226b2064c949135902ae45b89ac813f2df40fa4071935a1bc4301404f9356013c4d280d1133e185c33e876101562594038404f813e268c43d899b01b6260c0ec819312ca269402780c918ce318c2868be515d5013e0ec81930072303c5a785db0196075442488ff0fd6027c66b87f71346036c635822301e2134c6018c2912262694676804f1b4e266c49281ab0566010c30988a502ca07fc07981fb149e13ac3c681d31b6e06b42798d6483f7076404f8ced19ae036c5a781931336249401c804303aa06ac02789a501e2134c11182b3114a059407988f503fe31ac60785db0196212447f87eb0fee300c61489131a7a369c3c089831a4e168c5cf889f16fa13946a28be108c216bc2798d6483a7269424d84ed061e0dfc4ea416583f624b43d480cc81e3076404f89a310f6260c30184f318c5027e0ec81930072036c635822313060acc4d2809f110221ec0518acf09a60c7a04fc1d901b6269402789650326266c255848703a600e463581ab0556260c279809f01e2318c5a5860315d624144a288b5116e29445118a5d10d214344368529068e157c3e787d7013a1adc2898165071e0bdc40f409f81b626944b2848703a619f44cd82cd03b2064c01c8c6b044606ac15589830566214410184d31806229405183950a16000c6338057028a0f8421883ff0a1a077435e83050e6e1e8c609844b013d080e279848703aa074c33e81ab130607645518603083222d439d873514a2167c434823d0922199a0eac0d11349074e4cf80d11349036e10180db01a2269206dc5990aba16442aa81d31306076406d88b50356066c51184190dd22d2c6008969032628a44d2820d0cce1d7433e899b055600e41598487158229441c682650d6209f412f823d0d7a001429a81d4841b268c2798a5c8407267c06889a483ab051419489e5053e01ea0e9c98303b2036c20c81ab0dd2074c06889a483a7267c33e84750c86) (ReplayFast.packedGroup 6 0x2dec1de802b1522039425841cb87b202f46118a95031a29ac40a88bd1182141c0fe8cd911d6105420b828716b61e9454281cb0152155c5eb852f0f0905be55389a5135600b44cd800b004e019427584ed0562070416980db07aa043c19783c909a6094c4d3832101c6128c0b789ed07a61eb453743e3804e0af21eccbd9055d0ee607189a508210246016800915f62cbc0484097934e025c636404f8772013a038c3b900e10f561dc851683a70ee40e94077877201da1e8c3b9009d03ce1dc80f281570ee405540af877202ba050c3b9014226b20e6c3b9039a26b20f7c3b903dd02de1dc80b6831b0ee40c640e1877203821e4c3b9096d063e1dc818e81db0ee407641fd877207f2183c3b9060d03fe1dc80fe81030ee404042df87720b7a0a8c3b902a10ece1dc84b284830ee412042ef87720bba1cdc3b908c10dee1dc845886230ee41884373877211ca128c3b904a1061e1dc8186838f0ee40e3412d877204b44d64085877202121b8c3b91545066e1dc819a806f0ee401b408987720222168c3b905a109861dc8260859b0ee4166436d877228a21b3c3b913f9077e1dc81de85430ee4150429f87720a7a0cec3b903390d561dc83b313590a661dc829886670ee42b8428f87720a3a18ec3b9096d0c0e1dc841c85b70ee41b842cb8772130213fc3b904fd0af61dc8af685530ee445489ac854b0ee4410429387720a4a148c3b9131909f61dc836c84f70ee41cd4275877209ea137c3b917c509ae1dc8aa284cf0ee413a425d877209ba12cc3b9079104be1dc812e81df0ee407740d78772035a104c3b90411094e1dc8372849f0ee4301424d877209aa125c3b904b909261dc824a848b0ee455b423d87720912119c3b9152d08c61dc8aa884530ee44574225877208f210cc3b91279084e1dc8a2b135908461dc859c84070ee411841fb8772245a0fbc3b9043107c61dc85d905be07c20f6c3b90cd907561dc86e4835b0ee410941ab87720842054c3b9015105ae1dc816a83270ee41014189877207ea0c1c3b903a905961dc8c5882b70ee40d64131877206aa094c3b9032504861dc8558823f0ee40b240f1877203c202ac3b900a9036e1dc80da81930ee406441118772100a087c3b90f3103661dc8a12810f0ee4302405f81c626ac196800b099e0c04243822317da18d4098840b0b4215da016c9ab01c600b419689a4805b2694016805f0772009c55380d906e6269a02fc3b9113a009c4d2802d021e04444cc876b1356267c0e085a701b6145c071806300be1034043827d09a6100c4d38411126e22f446087a9038e25e41b5870f0baa175c18e8690822300b41dc89a5133e01840138aa706e6269c06c410f805a267c4d289990b4e16341198225134e036206fc22f04461c5a06cc3b91356267c25181c1113a26642d3800b0a2e009c0718937154e09fc21684ed09d617c41e98a6f05060aa4127850b052207b2043c3b9004e036c28b8aa70c0d00b61dc889d0452021c06f87a30f4a0364016810e810f0ee401380db0a2e26ac33389a5010e23bc44e89990b4e04443d380d902520922088c3b9113a08a206fc3b9004e2bdc08889ab113a2b1411483b9004e036c28b89ab0cce269404388ef113a26642d387a701b2037c1244111845e088c42c410f804e266415e82b1133a243433f81f681bf047c09087b681b30ee43d2802701b62a9c4fe402d913a26642d385810a8a00b2043c3b9004e26642d380a7113a20c42c085450b1a145c292802d8772009c06d8aa713f9002655380df077200240138373134e00b45a7800b01b6145c4d580e3166e266456485a7113a12dc3cc832107a6134c1178087001200b45a7800b181e2cdc2be80d90772009c25b84d306e6269c07189990b4e22741e98ac91356308c12c89a481b321d462683b905622d3c5a689ab004e036c28b8799045e12dc269832106e6269c00580e315ee03644d284ed09d604840b78a14810f2f0c11a82a513e20ac41bd89a480130ee4013802d169a2d3c0058c0f01b6145c4d58b37133226745e0823510ea308c0218b6709aa2f5c5ea81c1010e00242d3889d096e26943cc8251141a21b406484a300c2059443c85e30452278439689fd10fa048430f81f6810f0ee45a68b4f1356038c1998087113a08a206fc4f3135500b61dc82cb1336002c607802713562cdc12683b90596266c0058c0f004e2cdc4cc80df16ca2d8c0ad89f30a3e18a4418802d0772266406f851f004e2d94165899b16c618a4418863101b6145c08783b90a2e009c08880df0596266c0c489a507720b644d589990a3e009c5b28b630c5220c44f9815b01b6145c071832d094601840c1837518261c7c47841898772037c5b282cb13362d8c314815b09d2266428f80271062002c6078bd510922d9c5e8866717860d540e381890a5504464d38aa70e5d043e4ce8667154e071c25b82510e2a1c2c06486510e721e8c18186cd11e500b66118af710ea212441782db077226ac16981b50cce009c06d851701c60c845a880d9021e04444d2802d06cd09364cf8bd704a6099c5b1815b10ea308c57b82d90086088c0e08b67135e043c08883210cad0626385865081bf0ee4165899b0016303c01380db1356038c59b80df03122f045e18875091e13cc3d58c2316ce26cc5ea8223036a0ac41698aa7038e12dc49e8321031a)))) (q (q (ReplayFast.packedGroup 6 0x199c1918a23134a031c0af8749006e00c4439864915b100de00489ab0242241406c82910566133c4d1848706020f840aa832d0919002e02f804d0092266c4d380d9006e01cc1e488bf118201ec00589a280f703641e480c901b6094418180f1005e267c0bf82a10cfa00c40f5825d144614cc439810280e7002401b8039134e133c04c8a77045e0c0a01bc009134e133c04c80d9006e05cc13983d5007229dc14a8080806f00240178bd500922d3c1af84430866267c02687ab00be2f045e8829701b200e40ff84fb13362494079825b0242369c69e8d29134e26ac0cd827d134a33b400580c706d213cc5118b9f1346335c4898d650f5a0e3c47a8b7d071602740a38d45111600da005c00907c2002a031c50305dd017e00489a700720a9c466404d81b20a441cb40498012036415985bf007201244d384cf013226ac12481df113a268c19f83ed090e0c042038a6f131e05dc15381e8809313cc4d5403381b20a9443d8212805f00bc2e381210b8a0b2a017c00905be048408380d90aca01344cd8049005e268c4d582d30fe61eb41ff89a50946034403089a713ca026405b82b3018e081c323833f078e1ebc3548032809b00bc4d189ab09e60922024c0490b8a171c09082ca809326ac4ce84f302420b7c01789a301b201240ea895908320cfc58a4049857a269c03e89aa806f2a54048402f93561f3409089ab120a121c4d284a3135100b63bf807b05ee1b1a00ac009005e26ac17b802701b20c0417e802d0556005406c85c70b8a0db200ac3ed013a0da4194400b801200bc4d5882b090e017c20a800b001226ac41582db00be000451189a5005e01344ce8487065a2a9c0b5801506d2002200ac50b161600244d2832d0146293408680631759002e181843f0012088c03989f702f2002c4cf89ab10560b6c02f80011446005400989a5005e01344ce803902fe121c33e832d154e093c29482b301ba028c2858a4d06c21fa40238041094a01240ca8bad000a05f4031898f021a1bec0e9815b006e26e42af88730fae28ca039c0091356017c20a8487005e20ac5538073045e0c0c5a5843a80e700244d5882b00be10544d2802f009a267401c8487065a0f44072405f80122694017804d133a00e44d5882b090e009c19686c700be05b420b83d101c9017e00489a51356009c363803913f20c941a3808b00e603ac00489a5005e01344ce89ab1056009c02f83d109c5017e00489a5005e01344ce89ab10560f4400489a50016267c4d5802f105601344ce867d007227dc02f817905b6121c1968aa7134e263c1fd80e3063a22f43a380950146142c19481eb0062056451181f7149a30f2075c0eb00122694017804d133a26ac1e8882a81d7269c1598ae681cb00244d38099099e0fec164867081c7002401789a513560cb4243898f10562a9c072843f01c60b9c1ba815908f61a92071c009007226ac071882a81cb002401780391356263c415817d01c502462d7821480bf002441582db090e2a9c181827d120a288c21f82b301ba028c3568a5d02fa263a026c00913560cb4553848f008a0d842858039007b002404984f9074e08bc5a5402f801226944d5802706020bf417b802d005e00244d5830110560f444d3402f933a05a410d804505760794039808a805b00244d5882b154e269c104802b133a00244d389ab07a220aa015c0090d8e1acc04681670649009e00481c9005d002e0058009134a26ac4158090801726ac004800b134a0184232882b004e03444d3898f024600ac1c9822300120cb424383fb0d1a128c41582d900c2041c55383a50d6a052415c802d072a0ca4026857f076e00f4602805e807b0024134830901d600f2071c00905660aac11180dd16c10246004830118de20a202fca4d13c900f61fe8138805b0f5401e402b934a0cb4011802102b22b2a013c0091051002e00489a5001626ac01380d11051009e00488248017002441589aa8013002427989aa80132a9c01383c9117a009c1e4802b133e0ee406d83d500121e9447888ba8013266400485b1004e036c1b3400999da063466c8091004e094c69489a70792002c607831307c6313c59b802b09ee0b8447f8b970012096c07189a50f0626ac196899f077236dc6b2802d169e266c06d83d513322e7c1c788f516fa02f454a84871176230428388f106f61e8c07283d300be102c6118a4517322e02072c83303a1024601382531a520f240058c0f06260f8c6278b37005613dc17088ff172e002412d80e3134a1e0c4cf83b91b6e359406d83d504160e3c676814d012202f45d08a950f5a22ec28388f106f620cc0e840919a5205345c180bd050e104c1e0400980562f541f18043189e00b45a7899b0012002c607821c8057009c0158aa7079222ea015caa707c6313c0b78bc1012233b401588f519b20632015c027154e094c69483e3189e05bc5e080910016303c1898b37046a23fc5cb83b913560704016899b05a626946768b9f174e128c071878300ca036c1ea810f06420f24170825b133a010c6b28b4f13322df40e580e3134a1e0c0138aa704a634a45be89ab0946269c1f180650642002c6078313189e2cdc0b78bc1046a0b8404888ff172e096c0e08d65005a266c5d38b9f07b202f454a8487102a048c28381fd082a10b421284ed150a148c1078d3d1a8a16bc6a88d531856) (q (ReplayFast.packedGroup 6 0x401e801d154e002c0028039134e026406382b305be01940c3804f122a2b9c3c6811f02f221f41bb822700c501e66d3801d17aa308c01c8c0f133a2f044da8c4d10ea01346b28c2119ae34a467688f516fa35142d7839a80ef26d44cf8bd7063e0cd41698bc909ba013c47d8c291b4e2e5c2d1838b00be227c54a80ed0b5e35140cd8ced15be2ea4082405f979a33b45834025801226ac4d38039015e2eaa00ccd651b6e0902009c009134e00e4267800d007a009c00e888b00d2002c6278d651a7a30840028cd71a52031c60780431846004c1a3822b0ee62d1419b82a3133a2f0459d899f17aa26d426e8bc9076221d45cb804d0b860efc5ba889f152a141c67688f516fa35142d78019042a019c455887c803300c411e8214802336dc1bd400d801200f455389a7013226ac16f8079001200340088027003a222c553806904f60e7c11089ab001613b46278d651a7a30840108cd71a52269c0638039181e308c275861305fe01dc00489a705fe26ac2758021001a004400e8aa700d209ec1ce80190a9e0e7c110800b09da00e404c80c702ee0e841de83b5077605f40428025032e120403982d300e2233410f805f096101de4c783db134a33b4449833d00ba2f042f689b501fa073c0658b3909ba08d40eb8c2911f6168c5cb8b07179a227c54a850700ee2ccc57d88f516fa35142d7803705a6013c10a4079899e0bfc4ed83ab02ee05641de89a5067a01741b783ff078a29340cd883f04da00c201bc0090016313c5e08c2303ae2bec47a8039181e26d4065823511f62e5c5838bcd113e2a543e38a3f16b600da03bc009003a031c0cb84810702119c24b807309620b4c10f407185be0194038407380120acc16f8ac5009e01c613f843e804b002406382b3136e26ec163810b004a1862034c4f31355019e004803d133a24544cf8005003a00e44d3809905662b9c3c6817906ee089c031c2df00f2069202fc4971349009e5538009004e26ac02f80db134a018c01e835106820d3400589a707c2026406382b305be01941148ac509a60b4c1d4899f02b2199c4ea88ef1175017e004802700c600f41a8805f134e0f8401c8099018e0acc16f83950d5a0f7c5538065030e019c03b4027801200e4031803d06a20d4c1a0834d004e269c1f080991356031c15984cf0cc213ac4c780690012269c1f0898f135605640be843f08f62752034c3950d5a079c04b8c0b076e020c4638085024a002406389a513aa29fc24f84970f35018e00489a707c202644d580c70566213408586ad05f6287c03140678332062405440638012269c1f080991356133c24380ad06c1009e4d580271349017e27989aa807b26ac279803c809f002415982ad154e0192024c807079100f601e8048809b267c0058c4f0072303c61180c115f60bb40938b4f16f2029c59c40498012269c4d183e11356028c4d2403d807a00244d189a707c2031c09d84cf0602263c024809701060a6c0428a7f134900f600489a3134e0f84100803b018e04ec01e804d009e00244d189a705ea0f8401c82b3099e263c14e80a4809f231c024404d8012005c00589a713460f8404c89ab05660b7c1568b45045e0bd419884ed0462134c1d4809714de06440418085026629fc30c840100d2019a024c009134e0f8401c82b3099e0c04052898e807b00244d1800b134e0f8404c89ab018e0b7c0e082d308ca2a9c1518b45045e019413f82f5066208c42698a6f090e263c05689f50786020c0428a7f134900d60048039181e26d40658c2311fe310408e8c39169a08ec1514033879a03b2017c7d500c500b60ba8a00805726740da815c802b372469e82c505d608b2007c5af050e354457a8d528017002418a804902ea0aec4d58489001600bc4cf80d9005626ac279800b002a003c000802d10f6092c12c402d9356003c20a801501b201240ba84890016268c17b824d04d500ae16f8121052603843b78b4b0832179c06681b507a22462007c00b07a2002418a800b01b20054024803d13562694007802b06f21b1c019834902d200b44d185c5144600c45ac40338012002c18a80d9002a01244d5800f0d8e0c943b984d304d500b6004804902ea0aec4d5848909e6002c06c8169082e06c45a089a3006a00cc2ec824b110e0332007c009001a003a00ac009001626ac00a808d001e002400a80ab0306288c20c831501b2012401e817512d626944d5848900e6268c022804f0012012418a817512d610640558183002a01cc4d18045013603644d5800b134a288c53d80db091200bc4cf834f005600b417b8ab509a62b5c1ab843101f20fac0388511031e0c64026837d1096211c0e18541046e1e7c628855305ba1d540a1404f8d3e017c073809d07d9003e0078011009e03ea039c09b144626ac024848909e6002c06c887b0f5a2974147824b106a14fa02fc00901b226ac00589a50156060c5118a7b01b6106402484f306f20ca417380cd04262d2a00ac00901b226ac00589a50156060c5118a7b03260c54024803d02ea0aec27983a70102134c139807106f2297443689a30a16005444e899a809b26ac27980d9030101264ce83d10015005600489ab1346121c00a8430806f044c14387d509fa140c18d81708017269c024899b009a002c00480d901ae00bc4cf829f0eba048416f867d0ede0b6c0bf859904fa) (ReplayFast.packedGroup 6 0x24b42f6899d178203d44da8b39189a0ec40eb84d50f8e1fdc4e28c29160e13cc6768cd71846002c62782ed11ea0f645ec800919da335c611800b189e0bb447a84ed178213544ce89a5027e050406389250072010c55384eb0022206401281d904ae349c0368b5b05fe046451f80730ed21212012cd651b4e0e2c05e8a9503ea0852010c0090fea04540058009018e0acc2768ac5154e13ac40c848705fa01c200ec0090b2203142f985fd12f1004608880ef03420c1a007c4f30012001c007899f17aa269402e84ab1346335c19e892d133a2f046b28c230072303c4da8c4d10ea031c014804d088e125447d87f70016313c5cb85c304c60d0c008801d0042162c16f885903560b5c55381dd11c6043a010c00905be162c52582250016313c0638039008636dc119866710b206ac6d3835502f60ba43b383ff0eee2a9c462883f03a6056c423881d0e061e1c1d9401d8012001c255834300222a9c0974011934604a408f80a900621e240ce400f8012119466b89a300b60b4c00387810392031c4928039181e0acc02182df184634f44d28ced067a24b4251899d178203444da8c4f09e62b1402784ed10f62a9c48e81cf019613746b284eb12f208bc6d3810f002621c43428b970b862c1c00681a311c60a146db8afb033606bc04488d103c62d3c59c8bfd1b92090408e8637028a2a52006c2df18ca09d2003c009018e0acc4d38099007a00341ca82b7001200f44d589a7154e269400887c10f7e0c1c054833309a6071c20c8007112609dc016400780120acc06389a7007a00341ca803900221f043df80a9038e0e5c0288021154e269400e8333083201ac6d38ced135613ac50184ed1aca002c6278d3d004e335c6948c0f0086308c5e089b5039e032c26e800f05a601842518bbb004a00243e087bf01520acc16f8c2b16f61ec410289b70bca001c320872b0b9a00c2012c0130d0a2e5c58385c303f222cc1c5889f152a03b40cd81af0b5e2d3c1f98d45023a2ebc5fe81d8801f00e46078bc1136a032c67689a50016313c69e8c2317aa313415a8875061e2e5c58381f91166003c54a8147113e23d461584208027002401c8c0f184621d40eb811d16722b245a7400f9b4e0e2c5e089b5189a2f544cf800b189e00e46078c23042a21645a781db01822f4447a8105041a35140074011801200f40108aa719da26946b2800b189e34f40068395004e335c69480c70072303c0218c2310d221c43e483ff169e29e42ed884917aa032c15a8875061e2e5c58381f9004a26745e0805f024e2f4447a8105028a351454a850700c600240058c4f007a008455389a5001a0e54063887107fe1f2453c8bd50072303c6118b4f0bb60ad45cb8849004e335c012805f10d2049c676804317822f440a280cb061e34f443a8d29160e07e46b28a950a0e23d44ce899f0566269c00989ab09d6280c27682df030e013c48a811f058e0c5c02a8a45048606645918b390a361ec45f7820d006e0f6c231801080c70854106800f8b5e30c42a38a3f001d00960048aa7134a26ac4498009134e026415984cf004a0dac15f405f8072303c61181db08fe1f1a02ac23d122a15ac193405183720022023c1ad0399008627989aa803b26ac01080090016313c55389ab134e007427582b30072026410384cf072e0cfc69e800d072a009c66b803d1a52031c60780431846359443488710f92269467683ff169e29e419e83390f5e176c4248bd5118e1dcc065830f0f1a2b145e0812703fe076c16382d517a2061447a814500a20b941718a950a0e351410a80c302950076004803d004e00341ca801d067e335c4d58d29134e031c4928039181e0acc16f8aa7052201940c38c4f158a0cdc16b82d3058e0b544cf8bd5008e26ac19d89a4808f3594241886910e21f2447d8ced061e226c44b8b4f172e23d40c28263055e011c16f8187023e04a40cc8c2e808f2ce428d83e5115602a40d98239008e36dc122839900aa03242f18216808f00241488c4f1a7a00e41b980af00b1007655380091356031c159829100ca2b14169833f003a008619d89a4803b2f5416f818702520a446278039181e010c24187c908522d3c5e883911786062c23b40138012011c2e88108801b00244d38099070a002400e888b1a7a34a40138cd718422a9c03489ab001a06d44ce8bc103822f540058c4f000a00e46078495136a0ec45cb805f113e008422384dd1852168c6b28a950a0e308c6268875009a06dc06382b319da23d45be8d450b5e08540328067158900364d28009001a00f4013801d11162a9c034800b189e359469e8c210042335c69480c70072010c6118013064a0004012899d178201dc0068013064a0c344d587af09d6009c00e888b001613b46278d3d1842001466b8d290072303c6118bc1136a032c6768063113e2f345838b9718820ec414289cc80c734f4694801d1116009c66b802100d22f040058c4f184626d40e784dd1852168c6b28a950a0e00245e0800d00260c9418689ab0f5e1ea400e80210c26002c063806305a60a8c0278da700f200246948c211a7a00f4013801d11162a9c0348d6513560b7c117810f01da16bc6a28b7d0072335c4d38925181e308c0df819b10b2238c6768437169e23d41ff82cd03dd01e66db831080c7009c00e888b154e01a469e8079001226740068013064a))) (q (q (ReplayFast.packedGroup 6 0x1c005800f090e031c159814f158a0b5455384eb005a00bc0188329007e000c20c8667030607cc358820310f9000e00489a5001a0cb400082e7000e13cc553800b018e0acc56282d509d600b401780310652015c00180271b4e0b1c1ee863d0012121c4d2832d08620c046938ced00a61e0469e85a305be0754094888105ce2f544cf800b189e00e46078c230cce06bc2ad8b4f07fe176c42481a914b60ad443a8c3108222e5c57d8db705f223e407f40218012267c06382df135212941b183650cce185406f85950b220082018c009090e2694196802708620c04693800b018e0acc56282d5058e33b402987830072303c5ea8495189e33646118991012631043c68b9705160be451d83a3092e27543d38d650016313c01c8c0f05be308c1d68c65152a2d3c283884910ea2bec47a809f042900be004800d090e26941968001000e002c06382b3158a0b54275802d08620c046938aa705ce0e5467680530f0613cc6b28039181e2f5424a8c4f001e336402182df1846028c1ad8359002e151c4c880f7008a31045e08b97136a0be462683a310ea2bec47a88f9017a2a542838d3d013e2c245a78bd1070e2e843ea850305de07b46d3402d801200e4159807e805713cc6b2402785520862000c4f30001003e00482b306550006013811f0252000416b800f001a001c243802b083204c40c1816503e629740d981c480570024007899f0cce000400689a5065a0b7c0178009001a121c007899f0cce009c094811f0062000416b89a5065a001c43d800505be00b401a8093011a142c3d481f3154e21c411483ff09a6156c1c1802a806b002406382b307be2a9c0cc8032805f04ec08b811513b900b60888aa7055208a2013c009001a121c00082d7134a0cb4007899f000e0acc16f8667154e280c087888f083225dc101819b14ba08e4108400194060024002800b018e0acc56288c7000208bc00689a5065a003c4cf800705be13b40278aa709d608c413f84d3090e0bdc016843b087e05e411f802f006a00242758aa7065a21ec06382b3004e25e201ac009018e0acc03586e7033604b409983df0b222ebc1bf86c0805f002443d80c705660ffc526802790e201ac3eb86e7026e0f7a007c009001a031c15982df03820b4c0058aa7158a09fc49b89a4801b13cc0048007124a00344cf8bd5001e2a9c5e1899d0016313c4d1887b1aca335c16f801503da26946768da700fa349c0138225033200cc09740279a7a00e4607844709ba125402189b5179223ec5cb85c30f02168c6118b4f17a201d43f6814509ca2a5459c817b037a113c0fa802e801f00244d180270f821efc0548ced134a001c3c08d3d0072303c0068bd5092a267c0058c4f10f6359466b892500860b7c6118667008e07ec5a78da7109223ec1878b97160e2a9c0e98333060e04bc0ad82250b16080c59c83910eae1d9c38c819f028a1c0c47a81e3152a13940078215107a207404f4027800e003416f8037007a002466b800b189e00e4607800d17aa12544d1848311f62e5c01b8ced160e001c43d899f006a011c5a780271b4e199c22384dd0b861e0469e8d65018e249415980431846012c1178131029e25640cc823916720e442ca8719033e051446f88cf03c62a546e480188097268c003800d006e267c33f866710f60b7c553823110e225640e9815b04721adc3578399123e1d5c289403d807a00244d1899f018e0acc117814f154e267c33f887b06e221c44ac826102b6225c44d823916a900f6553810e806f002400380271b4e268c006899f0cce002c6278cd70072303c5ea844709ba125424188fb172e170c3c08d3d1aca001406389250566010c611803310b22d3c01e8165044a080c4d28ced16720e440a78b070e32067c0a288c711ea078c54a84e5042a07d40ec8d271756016401b403d800e268c01982df154e043a01bc06d04e100d60c18b58806704a408f80a90f120972013c9a310f607ac1198163015100962c8899f0cce0e3412f80218bf204d200ac7c914a60b440584011933e21ec16f884909ee2d3c59c876505322aac2d3881b0bfa02fc0f8400d801200e460789a50946031c0e0800b05a6013c0028b4506720a8c16f8aa704fe001c4d18061001a00244d284a300c200140e0800b018e0b4c5a2833919da0b7c151822f118a134c0278da709d62a9c13f8007009613b462789a310f6359466b8c2302760e5409e88191226184c17980cd061a19cc21e8bc10bde0ffc01a89b5050a21c45cb81cf00262bec3e0841f0b862c1c47a81511b6e0ebc0b2400d801a0a3448d8bc1136a032c6278cd7184613b427587a70bde0a143f184dd10f625e469e8ced1b4e012c6b280430f02004c3428b8715f6170c58388f503c6003c60e89130696238c3108db70112066c1208b39035e2a5404784bf079d003e6d388e311a236dc00a40058012031c4928039181e010c16f8c230392003c0a0813b072a04fc489802119ae0014169805b02ae35940058aa7189e13b4151804f04fe13ac1178da7118a206426980cd178226d40e784dd134a33b419e84a3152619cc4d880f5023601cc21e8b3917fa34f45a78485006a023c0eb80d50c6e27143b483cb11ea051451f838b152a00ca002c009001e0e540108cd7000e001409d891303920d0c01c8c0f0086308c5ea8447092a2694676833d00ba) (ReplayFast.packedGroup 5 0x2dd41d1800f16721c6451f8777022602f454a8165048608e40f685ab05a60b5c000801f0036369c3098311071a237c6db400f8012269c4ac89750b9e1a3a006c003099d001e00184d305be08bc46289aa800b000c26989ab05be001411788c4800b2a9c00489ab0016031c1598ac5058e000c26384cb134a0b544b180010042053c33384cf134e0034243800f065a134c1a782df0452021c20c8183023e01ac0f9887d137626dc132825f07ee0dbc01288d28007002400c8cd7000a001c6d380031a4e007443d80010036007c309803902e61e0469e89ab134a0084676800b189e282c01180c7124a303c15982df184600ac6b2802717aa0b4c47081c109462a9c0308ac5017209fc00a8817045e11044648b4f060a122c5e085db023a0c2c00980cb061e04bc3428b87077e08941c58b3917fa18dc0954027805635940138c230072303c0008a0b0fc6002c627801919ae137400280071b4e000c693801d10f6006c00f861302e61e0469e89ab134a00846768043092a31045cb81bb0b460e2c12082151b6e07d4308845f081e26745e08441087a26d4245830517920c2c0ec803317a221645a7402b89e626aa013c0011356269401084f30012006466b8005000e369c0018d27003a21ec67689a50016313c4d580390002282c0638c0f05660b7c6118d65152a0eb401382d30382128c5538061158a02e413f801511922d3c5e085db0026032c3428b8702c1009e67689a50016313c01c800114160d3c60782df18462f5424a8c41172e2c1c5e688b3183a21d4290801110be120a010c99f07120b4c0e08061016a179200cc005000e369c0018d27003a000400d801f0c261e0469e8ced134a002c6278c230072303c50587e3082200345ea849518822e5c27d81bb0b4600846b28019152a0eb45cf8afb10ea2a9c008402189e626aa00ec0090002006c00f86130f0234f467689a50016313c01c8a0b181e308c4d180530822168c6db800d17aa00744d5800b189e00e40008a0b181e308c5ea849518822e5c17c83ad00562a5200ec495062231042838b9705f20eb2006c009001626ac06382b305be0b4c0e08aa7158a09fc49b4007800a04440244005801200041598039134e02644df8003154e0192001caa7001200e400082b3013203a405d80b302e6069c14082890036008c41d89ab09d626fc11780c705be09fc4028441161a268c24088c709da26ec24282b7134a0e241fb801d149500064d5800905be0034005800103822a9c151827f126e2692000c009000a003400784870002269419682e7072a000c11588c70f520bdc01084308007002400689a5065a000417384f3133e)) (q (ReplayFast.packedGroup 4 0x240008d3d19da26940058039181e088c1598c4f135620ac4cd8b4d113a176c065800307ae0fa41ee83e107da35944d38d270582054c0f08781041e0b0c1678849061e23fc2d18b97000a227c1a2881b0335001600384108007002400089ab134a0cfc01c82230566000c0028093011a121c4d4835d0f5209ac01d84d31806229428584ae800f2a546db82530c7a369c120400580020024001800b007226ac19f8223056600140378ac50f1a0952002c9ab134a00240008223056600e41738b1a800700244d589a5067e005c00d8041000a002400d80171356023424380a3135201bc001400581460004004800b1056266c159806f020213cc564400380521ea2000c9ab001213ac2768001134626941968005019e2a9c0e0803905660b7c243893708321ea413f8229011a134c3c68247050610ac2184001800600044cd8007154e294a003caa70002266c2de85b913c209ba002c001000a04a44cf80a0800b00044cf88591335000e27989aa800300046b284f3135500064d584f3000a26ac4d1800309a60b7c00087c10f7e02a44624001801200144d1800d134e349c66b8c230072303c0008a0b0fc6002c62784dd018e001c19b8c41172e170c4d582b3158a0b4c00184d3124a0b7c403823104522e2c4ac80110252047c5a7887515f6) (ReplayFast.packedGroup 3 0x154e26ac27980010012002c415899b113a0004004800b1056266c00188670b7a265c0b28009000200144d3800b1056266c0018b8b007226943e4879504460dc426983691806028a002c009000200e404c822305661e3412a89ab0002002400582b30006088c4158ac513360b040698a0c800726ac00080090006269424d84a3133e002c415899b094a0b7c00286670336277c04d82f104ce0c9a002c00900020b7c252803904460acc251849b133e199c0cd89df05e20c9c054858715c209e43c640038016000c4d189ab0f7e0024000882b1336066c2798ade8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48008844000008000000000000008000020004000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48008844000008000000000000008000020004000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48008844000008000000000000008000020004000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 86, 101, 123, 183, 206, 210, 215, 219, 231, 234] 0x48008844000008000000000000008000020004000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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

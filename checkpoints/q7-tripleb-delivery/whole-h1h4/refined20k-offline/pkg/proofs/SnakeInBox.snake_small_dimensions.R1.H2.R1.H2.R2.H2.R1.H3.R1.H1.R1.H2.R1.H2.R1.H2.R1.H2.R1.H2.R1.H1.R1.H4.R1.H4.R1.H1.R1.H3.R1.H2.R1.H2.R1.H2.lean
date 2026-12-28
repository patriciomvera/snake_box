import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021e434859) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc48831) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1a626c49883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62f45d89b) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da374688cd)) (.fork (leaf 0xf21a432849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2744688b) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x110a1f)) (.fork (leaf 0x1622bc5588f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1722644b889) (leaf 0x138840))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb1d5c2b6)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d236464889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de39c5786f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14624c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2bc53827) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x115195) (leaf 0x115623444))) (.fork (.fork (leaf 0x10815f) (leaf 0x1ba354668c5)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844e899) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14224447889) (leaf 0x133836))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b899) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee35c63897)) (.fork (leaf 0xf21dc39837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x6b056)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1762744d88b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xb9d6c236)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 2 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc658523e))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17a2844e81d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3785f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762d459833) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c437831) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239471865)) (.fork (leaf 0x16a25449815) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f62ec598ab) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1ac2582b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e638c698b3)) (.fork (leaf 0x1822844f899) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19e27c4888f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x20230440841)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21d42a835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x102145) (leaf 0x7)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ce38c53867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1398c2))) (.fork (.fork (leaf 0xea19431845) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21c434867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63d4798e3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1922a444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba15429845) (leaf 0xea1941a825)) (.fork (leaf 0x1722d452835) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba35469855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22a452889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea39462865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1b235c6a8d3)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1da1b42682d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14e29451883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1a22c448889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a899) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x640a813024043084)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e26c4581b) (leaf 0x128649276))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11d88a)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23a472869)) (.fork (leaf 0x1422744a88d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c4c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c2344668c9)) (.fork (leaf 0x10416f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10f1a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3c43c8750e61c630851062)) (.fork (leaf 0x1aa2644a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3446684d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x123816))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63cc718b3)) (.fork (leaf 0x14227c4e891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23746689d)) (.fork (leaf 0x13e2444788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xea1cc1a833)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1cc2a835) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023fc60881)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de39c71867)) (.fork (leaf 0x1b22644a889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11a804)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19e3346588b)) (.fork (leaf 0xd219c32829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4778d1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15224444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1422741081d)) (.fork (leaf 0x1ea2d459835) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x128820))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722a453889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d239452865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1de39c678c7)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0x12589a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1c22844e891) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16224446889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xee1cc33863)) (.fork (leaf 0x1f22e45b899) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xee1cc33837) (leaf 0x12c828))) (.fork (.fork (leaf 0xd216424809) (leaf 0x79072)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c728c9)) (.fork (leaf 0x17627c4d893) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xbcd722e2)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d232463889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17a2744a81d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6985b)) (.fork (leaf 0x20220430841) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xea1541a815)) (.fork (leaf 0x1762dc59893) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635469893)) (.fork (leaf 0x1e61d439853) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x17a2ec5a8b3)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a233c6388f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x124818))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722dc5a899) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1942a835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x101147) (leaf 0x5b036)) (.fork (leaf 0x15e2ac4782f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xb7d68236)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da374668cb)) (.fork (leaf 0x1d21a433849) (leaf 0x122814))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15623c45883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea15429815) (leaf 0x620bc1682b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b235462855)) (.fork (leaf 0xf21d439855) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ea3cc728e3)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac3384f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e639c728e3)) (.fork (leaf 0x16625449883) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722d44c839) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x10c177) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc54831) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23a473869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xc0d7a2f2)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17a2744d81d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646b899)) (.fork (leaf 0x102a03) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x19222424809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e639c718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2ec5989b) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d21a432849) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2744888d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x720dc1a833)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc32835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422644a889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19e334658c3)) (.fork (leaf 0xf21a433865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de33c5786f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b634c6585b)) (.fork (leaf 0x18628c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61cc31833) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15229c52889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ae2644b893) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1ea3946a8c5)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de33c6588f)) (.fork (leaf 0x1da1b435865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744c821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a224447889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xea1cc32863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1dc39867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x73066)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x125643484))) (.fork (.fork (leaf 0xea19422825) (leaf 0xbbd702de)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 3 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a232463889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc758723e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2744a88d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0xba1540e815)) (.fork (leaf 0x1e62d459893) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea39471865)) (.fork (leaf 0x1aa2744c895) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x17e2ec578ab)) (leaf 0x1f62ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1ac2582b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c59873)) (.fork (leaf 0x14227c4c821) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fa3746689d)) (.fork (leaf 0x15e27c4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1d432835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x107145) (leaf 0x4e01c)) (.fork (leaf 0x15e2ac5382f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee39c63867)) (.fork (leaf 0x13e2744d88b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xb6d66234)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba334658c5)) (.fork (leaf 0xf21a433829) (leaf 0xced96242))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13623445883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xde19c17827)) (.fork (leaf 0x17a2d452895) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d22c454889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1378be))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3582f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c629451883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2023846c8a1)) (.fork (leaf 0x12e25449883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722d454839) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23646b8d5)) (.fork (leaf 0x104177) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4578a9) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17627c4d81b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbfd782ee)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xee1bc33827) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1d239454869)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3b85f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xda1341680d)) (.fork (leaf 0x1762d459893) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1171a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x13583a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1b43584b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba3546689d)) (.fork (leaf 0x19e2444788b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21d432855) (leaf 0x12a824))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x5)) (.fork (leaf 0x1de2fc588af) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b22844c889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb4d62234)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21a433849) (leaf 0x121892))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4d897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b632c4d85b)) (.fork (leaf 0x15226444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x108153) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2e45a835) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622a452889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1da39452865)) (.fork (leaf 0x16e27c4b893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1a233c668cb)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844e821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be35c6785f)) (.fork (leaf 0x16228448889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b839) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x610a212422843084)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c72869)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b846))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbdd742e6)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x120810))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de39c678af)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x14622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762dc59833) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635469893)) (.fork (leaf 0x1e61dc39863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3a472865)) (.fork (leaf 0x1aa2d44a815) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x17e2ec5b8b3)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1be3446788f)) (.fork (leaf 0xe21b43582d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844f821) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c237c6789f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc5a839) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be35c69897)) (.fork (leaf 0x1ea1d432835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x6604c)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1762744d893) (leaf 0x13a844))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xb8d6a236)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 2 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da344668c5)) (.fork (leaf 0xe21a432849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722dc4b837) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b23544a855)) (.fork (leaf 0xfa1d439865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762bc5588b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13225c4a889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb0d5a2b2)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1a233c66891)) (.fork (leaf 0x1de1bc35867) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce394718a3)) (.fork (leaf 0x16625c49883) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2ec5589b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e43b839) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x18620c21803)) (.fork (leaf 0x1822c457831) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x11e80c)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e324638c3)) (.fork (leaf 0xee1a433827) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23a472869)) (.fork (leaf 0x13a26c4681d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e42c839) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x15222414809)) (.fork (leaf 0x1e22c457831) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac2782f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e6394718a3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21a432829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3cc69873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2344580d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e29c4b837) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xea1cc32855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2c4578ab) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c71867)) (.fork (leaf 0x1b22644b889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb255d2b8)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21a433865) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x18624c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe615429813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3a472865)) (.fork (leaf 0x16e2644b893) (leaf 0x13683c))) (.fork (.fork (leaf 0x10c15f) (leaf 0x1da394668c5)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be33c6588f)) (.fork (leaf 0xda1ac3282d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844e899) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16224447889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xd219c32863)) (.fork (leaf 0x1822e45b839) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21dc33837) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x72064)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62744d88b) (leaf 0x125643274))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xba56d236)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 2 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae33c63847)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da3946686d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3783f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae35469853)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1da39471865)) (.fork (leaf 0x16a2744c895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee39c5b8a7)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac3184b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f899) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1d432855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x103145) (leaf 0x87)) (.fork (leaf 0x1de2bc558a7) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de39c53867)) (.fork (leaf 0x13e2744d893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xb6565234)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21a433849) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63d479873)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x11e23445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722d44a835) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea35469855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1722c454889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13783e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc35867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16629451883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x116a2b)) (.fork (leaf 0x340580a012223846010) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a473869)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbf57723a)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae33c638c3)) (.fork (leaf 0xee1bc33847) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239464869)) (.fork (leaf 0x1422744a81d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762d4598a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x108a0f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1161a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1181e3)) (.fork (leaf 0x16a2744a893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x102169) (leaf 0x123896))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822844f89d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15e2444788b) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ea1d439835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023f460881)) (.fork (leaf 0x17e2c45788f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee39c71867)) (.fork (leaf 0x1722844c889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb4561234)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e3346584b)) (.fork (leaf 0x1d21a433865) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f636c6585b)) (.fork (leaf 0x19224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2e45a895) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d22a453889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ee39c6b8c7)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1da1b43584d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227448821) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a224446889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc4c839) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b627c4d893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbd5732e4)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b232462889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63746d85b)) (.fork (leaf 0x12622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1cc31853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2744a815) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de37c688cf)) (.fork (leaf 0xe21b435865) (leaf 0x124898))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ea1d432855) (leaf 0x12b826))) (.fork (.fork (leaf 0x107147) (leaf 0x5d03a)) (.fork (leaf 0x1de2bc5582f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13e2744d81b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xb8569236)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 2 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0x122894))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63dc798e3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15626c45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722dc598a7) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21d439835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x110197) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1ee3cc738e3)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1662ac51883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ce394718c3)) (.fork (leaf 0x13625c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43b859) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x14620c11803)) (.fork (leaf 0x1822c457891) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13c848))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xc157b2f4)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1a433827) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0x104a07) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2d459893) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c48851)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e639c718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a432829) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63cc718d3)) (.fork (leaf 0x14227c4e899) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2744680d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ea1d439865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622bc5388f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c718a7)) (.fork (leaf 0x1722644a889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb355f2bc)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b633c668cb)) (.fork (leaf 0xd219c32849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4778e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f636c6985b)) (.fork (leaf 0x13224444809) (leaf 0x130830))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2cc4a835) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622a453889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239462865)) (.fork (leaf 0x16e27c4c897) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1be35c678c7)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1b43582d) (leaf 0x12581a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822844e891) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c6789f)) (.fork (leaf 0x14224446889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xde1ac33863)) (.fork (leaf 0x1722dc54839) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfe1dc39837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7506a)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1762744d81b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xbc5712e0)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b232463889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc758730c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23bc678af)) (.fork (leaf 0x13a2544681d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be3746d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x107151) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc598a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61d439863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ca38c62865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1722dc5a8b3)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de344678c7)) (.fork (leaf 0xd618c2582b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e634c59873)) (.fork (leaf 0x1822844f891) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19e27c4788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xbe16c2784b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1d42a835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x4f01e)) (.fork (leaf 0x1de2fc578ab) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17627c4e89b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x11b806)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d21e434867) (leaf 0xcf597242))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2d44a835) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b235462895)) (.fork (leaf 0xf21d439865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d22e454889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1d239c728e3)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15629c51883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13625449883) (leaf 0x134838))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f22e45a899) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b235c6a899)) (.fork (leaf 0x106a0b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc05792f0)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422744681d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1358ba))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762cc5589b) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1ac3184b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4e821) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3546685d)) (.fork (leaf 0x15e27c4888f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235c69897)) (.fork (leaf 0xf21d432835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x85)) (.fork (leaf 0x1de2c45782f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b22e44c889) (leaf 0x139842))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb5563234)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a433829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3d479873)) (.fork (leaf 0x1be2844f81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19226444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb215429815) (leaf 0xda19416825)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e636c69893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1722a452889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1be36c678cb)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1c22844e821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1a228448889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc33837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11d80a)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x120890))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1de39c6786f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c6985b)) (.fork (leaf 0x18622c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1f63cc5d8b3)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1b435865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c22844f821) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x12223c46889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45b8a9) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc39867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x6a054)) (.fork (leaf 0x15e29c4782f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62744d893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xb956b236)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 2 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21c434865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2444688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba15422815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1d439855) (leaf 0x129822))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc5582b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c718c7)) (.fork (leaf 0x1422644b889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb155b2b4)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12689c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ce39471863)) (.fork (leaf 0x16626c49883) (leaf 0x110619430))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2ec5583b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43a869) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12222408809)) (.fork (leaf 0x1e22c457891) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1422744d895) (leaf 0x12be50278))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x11e88c)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35a254cadb04d2077c12c44a58d361b9a251c8eb175623a224ecae1152e223c471449b90da2ea4438449780d209a406b4495930a261c16e449390fa21dc170449195c20c7c4718a96889f23cc227448f864a0c9c16a42b385662314227c8f705c10bc656e844f05e20b52246c69b130e19f2244c6f117221baa243c59d0b32036c242c10902160b7a238ca9715c108c6446889105b908b656c8231166e08b2159cadf11820acc462446b863a0c6416a444f871e112e02f80d288931a6434d8ad909d22b92190c32306420b5221fcf811f210cee19d8dda887b0cec6ec44378676375a218c33b1ba9108619d8dd286230c4467a4413862233ca207c31119e110361888cee88170c446764315862a339a204c31519c9101618a8ce288070c5467043f9862a337a18bc31719950f9e18b8cc887cb0c5c66343e3862e33121efc31719850f660058cba87a70d7463143c786ba31821d5c35d18bd0ea61ae8c5c874f0ccc620435186a230c21d2c351185d0d4e1a98c2286d70d4c610432d98260dac1968c0486ff0dac60042d795a20b5a1bacae5152e20444eb4371911e2b821b1c6f116f21bba1aac6570cb22bd21a1c10115ad0cee6e780011ba1009656b80fd004a040a197c05f00a90cae2da8ae0862f32fc1738cc0862b336c66e81518d421a8c56c815115c90c4667482eb19d503c66558ca9165231fa070cc9301c23252005c00b194a324c64a831100160d5c1ae8ca501e2314c6318c7500160d741998ca501e2329c6458c8d18fe31c4630837118a10c466338b2718d103c664a8c9318922c74625400b86ea03c41ae8c6506ae315c1aa8c4706a230dc18b831506560cbc19d831100163e3c7c68bc68017002c5ea431186222f8a19dc33b17d90cbe1978bfa86570cac6054315862a306a18bc343185103c61ae835706660d441a98c7918f6319c6348c6318a631546248c4b188630c461180f1065a0c5c6018c0517fe2fcc0af8bf081e3304c6068c0f01e20d8a1bac35d06ae0ccc6478c9118fe0db463a8c6318aa0dc66208c39162e30ea1b6cc7f18ce2c8c634436b86d62fbc1718bf086d70c5c5f943638c622b5a1aecc5905d2316a1abc33306aa3112199c35706ba0ccc1968317182a305c6078c03180a2ffc5f9815d17e10d761a98c2486af0d44619435586aa0d4c1a18c2686ab0d4461a4353983a000c60f435198560b946164343862a0ccc60c431586560c54604432b865e0cac5fc432f86760cbc5f5433b86760d0c7c68f8b17890d0e0058bd286770c445f04333862a0cb4603431586560c545fb432b865e0cac5f4432f865e0ccc7c58f8917850cce0058bd0865f0c445ef432d862a0c5c5fa431586560c545f3432b86560cb47c48f8717810cb60058bce86570c445ee4317862a2f9418b832b1f0a3e0c5de432b80162f2a18bc31117b10c5618a83171f0e3e145df431780162f3218acbdb06232b445eb400b959a2f22004c00916e2002a180c00916de002a17dc00916da002a17ac00916d6002a176c00916c2002a003c00916a2002a002c005160a001a175c0051606001a174c0051602001a001c00515fe001a000c00115fa000a173c00115f6000a172c00115f2000a171c00115ee000a170cad3159e2bc216fcad1159a2bba16ecacf15a62bb216acacd15a22baa169c00b15920022166caaf00150b2e556800a859325d400542c3903e001a15ac81d000d0ace40d80068563206400342af902e001a156c815000d0aae3f1800a85531f8400542a78fbe002a152c6b7000d0a8635a8006853f1acc003429d8d5e001a13cc6ab000d09be354800684bb1a9c00342518cf6000a127c6790005093633b80028487173c003423f8b9a001a117c5cb000d08ae2e480068453171c00342278b8a001a110c5c3000d08762e08006843316fc00342158b7a001a0fec581000507ee2bf800283f315f400141f78af6000a0fac577000506e62b88006835315bc00341998ada001a0cbc56b000d06562b480068327159c00341918aca001a0c0c563000d05b62b0800682cf157c00341658a76000a0b1c5390005058629b800282bf14d4001415d8a66000a0adc0070a6200120acc0070a5e00120abc0070a5a00120aac0070a5600120a9c0070a5200120a3c0070a4e00120a1c0030a4a0002097c0030a460002095c0030a420002094c0030a3e0002093c0030a3a0002091c0030a36000208dc515001104662898008822f144400441158a060022089c4ff001103e6248800881ef123c00440f387520022075c3a7001103961d2800881c70ba400240bd85ca001205dc2e3000902de170800481630b740024093856a0002048c2b30001023e1588000811b0ab4004408b854e0022044c1670009021e0b28004810b058c002408382c2001203fc15f000901f60ae800480df04ac000405382520002028c1270001013e0498004809702440024049811e0012023c08d000901160458004808702240024041810e001201fc085000900f604180048077014c000403780920012018c047000900ae0228004804f01040024025807e0012011c03d000900860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x3c40888c931932320c1a983ab98ce02ac634409f8756324c36b86b1013e0d4c6428c6b075218c432683a506d619941bf8bfd16162ffa36bc3ab19261ac463f8c8306a6027e633809f18d11b560e886cf8516097a2c9ce930b263a52366cadb0f4a2e543d446c385fa0c0c16a46c195321c6c2fb40b3816602bc16a449d95c2204424e46b987720b52081c10315ad14f617188290ab214f235bc90d12262bd235ac45915cd19963328c1087570eac64e451f8a3e3d52359c51f1ea51ac61d58c9e8c9b193461e46318c623132357c2f315cd1ab656f87fb129e2302355c84f15b91aa605c81dd0c511a9e1028b3104111a9656f838507162b74351c7fb11910c3671f830d1c8118a6172831d0c511a866bb875d1af11a46573846308fa0eb422c468d9d2623e474a468b90a600d2344c701039a0b8400282de8d0f36d41478db28d0b36146c38d771af235ac5a78d628cf738fc43f8e408cf31d1c56c467781a62c7c06846758f961e8a339c5f30f4511f650f847d15c919c60a7841c8cdf123c25a466d90e2126c20d881315c11896249862505c119ae05a825e8ccf05343e28ad88c5b29c45358af488330b0426c83ec87b323d44788af4878f036c58480d6874f297c4478ade852f2b642d984ac851f1f3c56d828f052e2b643eb8ad686db2b6c135825486bb07cc0f882d486af16cc31c43338d3e1b9a18bc17704a90c561ac88f915bd0c461da846107d9038620c8ae481bf0b8c29e40bf884a13aa005c6670cd60c4418a835119b20c5c1e383a700160ccc1ab835d197632a465e8c6706da037c6338ca9187202fa06fcc4118aa03846348c67195632a46248c4b01be18b456b40e198c631446308c771916038465043a7874e31c41ec80f1190d0f1e1ec80f1078e322c651800b197919ae0bd8d028ccf341468943e782f634021a8c3e70cce0eac6518351078e3232333ccb9075632746498c95196e32ac5958ca887570d446448c8706da0d4e1968c6c86a30cb41d38c72865b0eac333866b06a20d4c332832c8cd7193461f46678c62313a332cc0d0aba303a331cdc1000e370a330cdfb000a37f232fc65f05ee382232fcadd10563822297c52f15ae3b0c1ce8ec48a5f3b0c2978ec48cbb3c942328f268cb33dc41808f7287a73de40048f7a878f0e9c63b83d30c620d5c62943a7878e196432683a68cb318c4628464d987201ac61d417b99ee33e40bd8ae68c972b846f688131bdd190e1d684b08c832b6434f87c50e9d18c66248079189518ae56c869f0f8a131a314c06100a9189e53a870914c118963fa88548c47252c4a28af48c431d643ab84928bab220444282e08ba7174c2ea82dc845f2b6456b85a70c7608bc3a6461f8dd60c4c0dc82e08c2b2b7c3068bb3118d08fe56b8221047e18ea306c8bf15bd18260e78af286271b9c12e86ea861f0c4c18782de8c071f4c34c86e68bff07340cd45f794b22ecc53045f5807a010410145ef8c920b822f3c1d303aa0b52017c485005e03522f1c235027208222edc03301b9176626882390409173e0ea80548b9b027456b45cb88c60edc1f645c9884e10a416f45c78142029416a43cd879e0f3416a445d88ba119c57945c58a5e2b5a10ccad70c7a086431c45c391822b7a2e0c4c3076a12d22dfc23705bd16f603480d28b773c244f68f0a8593244448a82e085570aac1648af48b731bec57a45b784062c4c103446588ca2b9a2dac13b09d51686214813b07e1167e5738b5908b11676214813b07e5130645784c08b3727c457a451f9e9e3d4428f8a7b15bd164e484890305c116463b48af48b032b9440385290aff27bc4fa8af48afb13e452c457b91ce2b822bccd2d1a8515de6bb823b1af115d64b58ae08ae3259c498456f8b4e1d322b6cb770c8515ae4768b8111cd04160828ad68ad3232456f456790222874273456591da2e0c475456395b21f4c2d687210a1d095612a8ada8ac3133c103455f93b62ea44ef42f59e720bd479d454d969609522a4c80f13ad150e7848f0b13f627f4170452595c2204454b8524820f2b5c14c81068a77041c56b453985c21fd4464410195ae2c6c080432b94ba2e7c531407980f20cac56b45379cc639e229acecf05da3b42298cf5b0a6114ce4b58ae089171d4456c42db89160b6a28ac5151ec914c628a8f62869b0d3456f452f92de2b82296c9dd15c914ae295863e84af2b6c12b8b4704a514ae5ba86408a532b944ec8bbb13b9146e54b851a8a1f143c56c45278ba6160a292c4f911c5148e385867c8a1b2a94286434d86962d4c1a645219e1210ac785451f9e9e136c7a8451d90e62de4438451b9022238a28cc90515e914567af82fb1ec1144e34f89d68a0f141c56b45118e4a1c8c16e450f9532143634f874689f322a427c450b8f4e2e7c3d645078c722e1431d45038ed213da280c24305c113fe390871f05b913f621584ea89f71a6416e44f9914e0b7227bc87910f62bd227ac23f05c112fe25f8ad889e72a345498af489db202c43444eb87e22d4c1f944e790d62eb443444e384ae2b6a159c2b315bd132e572849506e9094e1298ada898f2b6438d8a990e8d130645682dc80f301e456c85b715c112fe38d84ac89770eec1ba44b385c2124c402887080db01b42ce8ade89630fb41fa8083084e0b7a257c8e3055e23a2256cad915361d1a255c26900ba) (ReplayFast.packedGroup 6 0xefc442c4c309691e3e02e878e910309dc099819c90cf17a43584395872a253c56f4865860a0c1c16a439196e600d41c8893701a601a456f485f9302260c16e475f89ee1d7c249485b93021ff6405877e87231ff449e839115bd1ff64a18adc858b0b143fe8adc8fff2b7c49b85c28fcf09240ff47e581b62c5406a47e380ca035a3f0ceeb1df910de76f8ebb086d1f7e74b8ea88fbb39b474447db9cda3a0a3ecce451cb51f5e70d8e2e8cc7386c71a465f8cc6197a3e8cd7d1b251e8e6be8d988e2b102c6b346899aa2359a343cd511ad90fe61fc8d428cc3342468f417b82f6346232ecd091a31192e21087e71d31108621087e51d09108621087e31cdd108620287e11cb910161d486871c8d0ea61d486611c610ea632583a9080a10846f2464b8c9638721d4c65d07521f7c6d5465d8cb21f746ca46598a4e1f6c6bf452788161f646b4440b88161f5c6a9440b87f21f446a243f9873e102c697439f82f60fe468d432f85ca0044190832e82f70f7c0bd8d0a805f006c00c809d005d02863d9839e80ab0b94050805f03d20152291c6f9038a1a2228fcadb0d7a1f2c2f687a28a0b1aec4be82e70d361a0c29142a39152162c17287150b5e149a040c2a301010b4628282d0865b0cb43ff437f865a32641bf865d19610f7e19683df0cb2326a17ac2f50a3d1996332851e8fd70bd43f548598cca1faa42bcf071e2d21567828f1690a73c1c78a48519e0a3c52427cee51ded21367728ef490973acc29a48459d1e3a92420ce911d4520f67478ea29073398c73d48379c76394241ace3d1ca1208e71d8e52904338f4729481f8862389a19dcd9f067520766d0833a903735d46c448199ae6362240bcd751b1520566a58d5c8017002c69d4801801634e23ffcc9907bd0cb63ff832d18dd1ffe6358c8487a73da41e944139ece0f4a204cf691ed90f9e7b38f6c813f027c69143a5813e3482005c09f001634921a8c3a51a19027e3ff83e70826102404f835119ad1ffe1d28d108fdb0e9468743d39ed60f4a28acf5d0a29147e7a6851e8fd73d2c28f46b39e921aca3f4cf470d650bd679182f48ccb3c8417a464d9e3a1992318cf1b0c9914d67608630887b3afc21e452f9d7a14d42978ec88a6b14d476a47e79d021f9673587e39cb21f8672186879c5a19863258e18886337ac218440f9bd2103a206cde70819197e6f184048c97108432f86611bc2192c6f846618cc237fa32fc65f1c150cee6d8833a880736bc20143e39b5a0f8a331cda9075110863ef84210cc6369c3438db68cc7198c6e247df9b221f766bd87db9aca1f666a787d79a821f46695840b9a2e0fe60bd8d0687bf32bc1bf417b8cba05ec20583f919a232b41ef417b82f633ea32ecc970cb331ac640436b97fe0daa21fcbfd06d50f4e21f83d30cb23dda1e9c3d31efd10fe21f865d0cb23dd232ec3d31ef90bd617a8f370cba3cb217ac2f51e8119963328f350cba3caa332c2f51e7d19363268f330cba3ca2326c2f51e7918c6318852f1d9918c629a8ed8887b10f42978eca887b14d476b4437886e14bc76344378a6a3b4a218c431086e192c6fc44378cc2381a218c65f1c25103e20784310c9637da218c6611c09103e32f8e10881b1034207864b1be9103e3308e02881b197c7074405880a10343258df2881b198470044058cbe383219dc33b080a1a1c6df44058cc63732201c43d08061a1c6de44038cc6372a1f1c43707c61a1c6dd43e38cc637221d4c43107521a1c6dc43a98cc6371a1d2c3a5081e027c66a8404874b05ec67f437f86fe103420183e319a50dfe0bd8cfc86d70ea4318864d074a0dac1bf86648f9f3cbc23e8f308e27260c34187130cf91f0e75c83871d6d1ece4b68ae08b7323d447885b9089d0e9e26284dd09b20e9a2e7c2e500ee173a096c2e702fa052409647ad84ce04fc10347ab800220c440687ea8f532b6c0bb836c8d4b0e0c35247a787062b7c53986a48b070b942c485828ce70b9402e80548b8b2b6c3e58672873b1e9c1ce85c48f4f245c1bc47a585ce0ecc09a812c8f2b0b9404b807700a91e4605a81e70516060c12f478f85ca173a2dac4290b691e06172852689770eb425d448d85ce123212ccadb04aa2cfc12c4777833e2cb40d045d18b2e0ba43bb89130ba104060808104895f12bc570450b8a162b6a04ac2e90129105620a8ae48e9f1d3c56c474b8e962b623a6c74d15b11d263a48ad8868f0d1c56f477f80021faa3bec9d915c91dd64f08ae48ee7276c57242fb85f62ac23b8c00510451dbe4eb8ae48a13277c5724301860214223b6c7a915b51da64638ade8ec72394570475191da2b823a3c8c315bd01ee03c8ad100f51cee4628ade8ae7000c2b9473985da25da39bc85515b91cce4298adc8e630b9c0964345868a2b7a1a4c34915bd0d2e1a58ade869f0d3c56f472d85ca015220bc41715c9107e20f8ae4883b1074572441b88362b92026c0030099116622c8ae68cfb0b9c33e4729909a2b72393c30115851c464288adc8dcb23a457046e191c62b82004c009158d1b6e3d58ada81ff03fc56b40fd81fa2b5a36bc25915b5096e12d8ada8c7f18fc56b44a389462b82358c2e50b0518e631c8ad68c7718ec56b463d8f5a2b6a28bc63d15ad10ce3d38ada885b1e8c56d43e58012145a1a9c42d08662bca04fc3e5013e32cc65a8cab1952))) (q (q (ReplayFast.packedGroup 6 0x3b825a8ca011dc513be2ee85e105b90f964aa8726858f0b141638ade853713bc23b839b05360f925a6c10b005a036a5a5c14d0e612d2616f85c9057e0fba018c19d0062068a33ac67515b52d1e0bb8ae6967f2b7c16e8b290fde170a0c2c183030a0b5259dc5771b092cd613581770339036606c8b0701ad2cce4068a1e96571d1c5d0873a9653226c44e82dc964f2a6455cca7315712c8e05d82de915f00cc13b88ae963b156c50e8868963335dc1248d78962f1c6c54d8a58962716ac2bd425995b609a412c4b0d95b22a6434f874e96172b7c1c1834c961332ac3278ca8960b20cc581c95f12612c06034806b0b852bfe06a8b1301b129ee53d8ae095fb018c11b820895f700cc1c785bc89a713642694af995b610cc36d85ed0a212bde1868e331c2a387a578c749172e19e2577c39d01462192400c82510520b7221dc0a904d209621d2c9ed08762b92005c9f91002002c5418d1480170e940054a0195ce3b6c1dd8edc93f333340a08cce8f9f1f3c5734425884a2b7c50047c38f8627e456e494392862b7a503cadb01360a445034aed807e00f406b4aeb95ca1054070811908450296052826b0052034a574c02908c62b8e09f819c9487294c521876e95ab239c5074ad390de0c4c2494ad19956044465442b1856214224bac97515b10ab615a82ad0ea106060c081990c7504961c6812501ad057e0af815d0c7125fe31f816d0c71169e56c85a712fd2b3e5be8568959b2b7439987370a8e11940ce47818b5a1e02565c81113c52b2656b85b30a0d2b1e40682dc8ca709bc37442b185621dba25bc4b709691946329865115e92b1656d826b02ee138a4d9cadd092626cc1704ac3810e0b7a560c69306c51fde56e849305c21fdc39b4ab395662b6255cc97914b92ace54c891890db11f44364ab1952e128a557c4e909692ab603b8054955301cc4e24a9d85e62b724ddc6e113761d4411082e0951f2b8454d856f8b661b82269c069145d089e11382150c7510fe6bb87671af10dfe2698300865b2b6424986210add03c619680f106fd0dae21f803506d52a2e70f8e32950f035c01580d29507349c0e18d2884872b841218ad889472b84227856b094620242d482e094ff16bc16e456b8ad62b8253ec55b15c225ac4748a7b91ee16a43724a779dda3bfa533c76b05c1295e03185c8859f2b7c1628acd059d29461f3841293cf0ccc34f89e6949f349c3808d28947f35346aa4a3b95b21a4c377829f091528de56c86930e9e0a7c3774a2f827e0802516c4c5096928ae0858ad6945335dc3b58d7885933a4c1648e94944f04fc1f94a218e9a09bc33c422b8ad208ac2e14a1f8fde1dfa50cc285052a108a509c1e703d20b52507c1db03ba0b52506c0750129282e4368ba710dd28262a8886c940f2b6c135816b09c5280e69386f91a5126965728efb0a4221447808f11134928066ee82c71bbd26d64da8ae093f33adc1ca8eb8884b37741628dde848716ac37282430e99108e212842293eb1d4411086e093e700d406a49f1953616cc14b826f0e99279e0c086ee93cb1d344ebc75513ad27862ad8ad692332b643ab891880db01b42cc80d293bf32ac65489dd823e048416f49db8cfa0b724ecc2e1089e201447749d78eb62bd24e5ce8b1d3d13ee0b384fa938b015c39649c182aa051c0c8861e937b0b9416a41938326059c31d49bb95c220143a882b510e526d64da89b9889e1b9207bc0f715e526de24982e1100a21ca4dacae1170616ac4b949b38fee1c424d5c69315b113ee0ca853f09f61bc24d4c31505bd269642c864d0a2a1fa41f385310825108e2118af2835306440d4863a93471d64170499f85162b5a4cccb5706f126566aa8d6a931f1aac5d087109317163c35849898ab6159a27acae115ae16cc37284af09ea18fa4bfc7590e9925f62cb88ca92ef201417049758eb216ac3a6496f95ae25ac4b7497395c2113c17088050ea125be56b85b30ab618e24b6c58b0d61256e054838306f1255e29f80de92a72b6434987570e9d0a9615282790e9d25463fd81978e52065c39b453995be0acc22785970a71250e22782e10fea1da249ecae702ee24ee57384630b3d24e656b86470b5218fa499c5af0d6124b656c869f0b662a9433c48cf919e2b62356cadf15121ab2495c0a3014e0b52492c47d090621a2491c2dd11fe037a490c1ef03da219248fcad90e9e1d3434985a70925246634b874e917f130c45f4917833e2cbc0d240e980f203a431c476588fa11e4434475f89261d943af49158d7e05dc216491183ca078c4324907943a0cca15cc469027e0ae40bc819c857311a409f82b911da0672481c54101bd23fe35e86bb05b923b60b982d48abf157c57248eb8512097a474c86910da0ab430f43b187660ec416a48e7805216f2472c14b0e61238e05188b091c32b7c2c78a8915be1fec3ff48db85c2124c403887291b325ec4be82dc91af1fc43bf46258c4a2b72467c5a70eb223362458b930e99136e26d84c314bd23260f3812c918f09a405481d104bd23164f489eb05c1230e0ee81db10c923063f887aa917f136c52d46b9876e1ae22dec2770b7922f609f846f058210645b183ea916f1f1c56c48b383de07b416a48b184ee0174069414982921cc21e4c3cb07920b52457c46f027e22b60cd8b39033922960dd81bf05bd225603483469113) (ReplayFast.packedGroup 6 0x16cc5e74257851e097c12b81d1116d30be405855705b919de2d9897e88970b54495844a871f0e3c0198676985b17a42f682dc838307040de8af297631634358404395c21b845d88762807b010c023803d012930ae0bf825e985334143308d311a662a0c68a865c95432b6c054826b0a9b2b6c2a684e2870f0e1c56e49658faa25945508008984f2b6c1338a0f04a9307e2ad8c1e91d707444754c2597ce23f674d8e9d0d1a39fc3ed45c795b609a42e382548a3323f428c481390262b82611c81115c130860348200915722ac5704b4f95b609a405482548be32b6c2f88b4e983f1f4c1994ac995ae25ac5644c1d9aee091c6bc4b2589ae0c0212dcadb04aa2c9412d4b4f84d2095240dc7c70859205e40d88171aee35e46b78d63169e358260dc937112e24c2427c2690f87077c12f45358f86213a206c535109d0f8e1f1840c96a3027c69b484f96a2213a218cb511de5103e2078425086238a25aac40f1c492aae2078e228a5f14bc5aa443d9d6210f2278cae1155613c456c48c384d2230c1004955825e255260ccadb04d2283c36b489584d202a40bf88ea8f732b7c26c8894858b1fcc162406f8f6a1ee2029c06f08aa014a425cadb0f96212a599c825166527c64f88ad890b7229c42d4c178e1a163c43348c192f6230260ac2f315cd19c657284e90ce11a2e3458adc892f0e0c24b432f801a0cba2f5c8a30bd52d86441830f110e2d825d9c4471765094e1298ada91cb0f144724b2b96562b7a2d1c7070b0e168c358498f931e2b72330c7ed0cc1304e56b807502052bc65788ad894c72a5c5314c118f6625ac4af8ad7016a0de2607c96b15ad303653c8a5e98172a6c52f43c387860f1416a40ad815a1cb2604c5450e65301e3fd8a891195301642f8a5c980704fc0ff45658aca2b82600c88f152e2ae25ffceaf08792ff62ad86e697eb1a645fa4bfb95c2223c54d86e497f302a406e4bf78152035a5fac6830cf92fce0cc816d0de12fc60f58aae97df09a4102434f8e120d3a1dec3bd077e0b5205cc0b90e592c3e56b8103161e0412426c7c310992fb601480da97c716ec572439f873e2d5c2bc8a831a292c465f18ae10d1a2b7a020cad702062c4429d403d807a01041024beb80c60f1a5f4ce9b17cf2d54755852e808f011c02782048087010c024820497cb1c6438b82dc8b7f007c00e8017046a16fa5f1ce9306be3a525f0c01f003a277a2f7c5ef0c892f5e0218bd697bf1f1c56b4bdd8a42150c5724bdb8cf62b725adce3f16b639023efc7df086d2f663e286da97af01241014bd595ae259c31c4b8795b610b45c386da97a72b642d5876b171f1d345c7874a97131c1c2d8896c8bbf2b5c14581028b17177c2c58707171120ae0b8817505a90bde17b882b15b901161008045040d2f4656c8d610d422dbe6b58d80941b31fc5b741a7805a06fc0d345bf890a283211ac2350b7d105618d84c9096902de20a80b70839239e34a8a1d0dd22e5437640a78706029c4734bcf95b225fc51084f48a1b143456c472195b216c439084ac979b227c45182dc9713228c590c5b10d61190e26c82bf0c850d4e086810f06a61212342cd870d0a35846b5425384b62c84129452b8a562b5a21fc43f14520b820cfc26b033d1406510874d0a0215ea0e5c4951711071e0e381cb15e5026604b809905a92ece215844515ca0b7c4fd8bb297972d447784bc982e62efa5e3c7b714221c9a4f6c59505c110e621c89ed15c92c7e2fd85f905b90d2656f82bf06910ab6156851c8fff01a403587fe81ff03f458f80fe962b01e437048e582fa2392532c71b069f2a6c532434995be0d3c58a8348978b0afc16f4b918f8e19e23b9cae50eea2e443b94bc388c60fb25dfc469177d2f063878a7914c92efe019819c858b1fbc162831115b92ef639883ff07e52ece00182e0975f01e43154bad84de1bb25d4c80f0efd2e964af8566974304cc5cec27704012e5e09b83ec84ff09fc1004b93943a0dd2416c2dd092a203c416877e94570a3c3a745fd8f6a17f451587b8971b25e45c4ca9714c92e1601b802b034128ae2f98a2a8f731ee401680d497030d0c01f80fc96fb38ac7248e4b0cf6385c3eb493387060c7c4cc45eb8bd624ca5bdca9914b1073656d80a9158907166938d29038a073416f45ef8c8e17ba5bac20100fe081228bc55b0a2d0516086810f15e504c609881450e612dc6024804303fd2dbe07883df15a2324a5b6c4c5155d2b1e50e84a5158e139a5b5c4c9068d2d8617582e080a7014c20a495590be235a4a4c94912aa2bd2567c2c710021dfa500ca1710f6282a4d2cadf159e1d1a425c5d70c790fe64fc8d1506d631fc68283f88f9f1f3c4d246658f9e19923e1c7c3109510de50087c3086d18c63e786308a5f1f0c29747ed93f21fb232fc4250cbd1036212840c8cb327e41b586591b31103e212840e903f109440f435193f20d4204fc9f9013d0ea64fc842506d60ea238ac9f906d61c52293c9f906d6149a210c36b084a27e4210440586d627e421284051cb505ee1b589f902f52d7e1b589f90cb2364a5abc9f906d60fe21cfc9f906d60e7a1efc9f906d60f7a078c9f906d603c2205c9f906d6102c6b648158016205242cc7cf10b10bd63e782f48fd71f3c3f5464d8f9e1932427ca01109d2136500884c887b1f0c21e45358f863ad429a4b559402)) (q (ReplayFast.packedGroup 6 0xb452b80d89a131fec539822a9a0f30b416e855701bd05260f6814882332b9434b89fd0ef903fe56b810101fe04640a24d03813609a436a4b97898a2e5a680c2dd19ff16bc60b46758f9619d45cc8432861b0c3470a4cfd96fe14e267dc389060133e63eb87d899ef1fbc5d44cf591ee2caa679c0ff15ad33c62428100848335dc1208d7899cf2b944048ce699df1f340044ced826e1cc2675c71f19d31a6433e4a7b95c225ac53d4ce793f61df2589cae111ee2c4a3fec7190ff909560ec871b04aa099c56d47fd8b622ec23f9c28304bd030e3f987fc8183030c0604ce583c6335a624c88f1891338e682839e818303040ce4ce182a6055c2af47818b1a1e0266fc7fb0b85337637c88e699b71be438082e0975b0a7c5d64c35826630d266ccd77167635e22afcae5118a1dd42af88070d2e0b8266bc1330e6105b60b681990dd533564c785450c49194e09f852e8c7f0a7c32944e18c7e0b8225bc4e1096d317e09a8b3496ef124c62f4b5190de2ddc4394a0d8ab21b9a3f4c7e915c127e64fd82e0917f220c17047e990221fa2449c1950dd11fa6570896b0b662a9402147cf8fd214c238ec2dd0c97202c28e452f89ba29cc1f643ab8756283221bc8bf08621f3a17ac8bf11260bd21cfc71d07560e7a212c8930e3a0eac297436b91260eac38e8b51086e10941b589f90c963aa21fcc3ab0e3a0fe2669c8bf0f9d1f6644987d88cb30eac38e86589073224c41c4537912614da38ac3ab0e3a1c52293c3ab0e3a149a210c8930e3a0eac5a8842082f70eac0bd4b5f87561c745af4b5787561c745ab40f1875603c22bcc71d0af1102e38e83ab0815205638e881480171c740058d4b1abd145645f85148a6322fc2984cd19126397a667c71d1a91333638e8d4684e3224c73041bd84e206f40d145418a8214f231fc80711b62ddc437456d8ada18fa665c493141533264b5855710d1331e1438af2998b0b9c247486389de2e22430c55310c2218c2278564998720443ba452d95ca1a544f5852c93471d5c4d14cc1826a1cc2202c13f098a0fb207bc3f101ee044e1f6811307e10ea638e889307560ea43ec8cb1080932fe2bb8d60997b360c6a68688887310e465dca7300d22b7a65cc55b043223a23d1c7a307c532de0198135196b11bc0ce4c53826e314a071c0e301120b7a659c13f18a532c65ad8e2a917f2b8445f8ae51eae2a9c7ac48bf9eae13c47ac48939caa22fc72a8ae11126395a45fcadf063e395a342cd710d091d7626184dd117e2eec52f42418eba090456c4b3b8492091c16f4149826a0522306cadf0fea183238ecd3d03b234fa0f0cad91ac635bc59d41d983c22b6c38e81d915b132be1fa8b3107e132b61ca8adc994f00dc16f4ca58a461222651c807193532865e58f0091db05e44764c9f8fa2197a64ec13509d5326e2ac886e9933201c4374c97898a081a648c28b02ee09ac04d825e991b04fc6464c8f876a13145134c8d84ee2bf2645c07901f9322609b812c990f2ca456f43df87560f7c5064c859aae35ac5284c83955638da306cadf129a16643064c81943a21d2513c463144d31f61c1809d06f12c2609f8c3287bf0f7c0788b09192924f657383b5127931ee56f89370ad12eae03580690e8d14b62968bab0a1131e60bc8173091d24b656c87d312590c5e56d826715b6077c18b4c77805a009c0cd4c75806a00cc39944b185be0afc2584c738216318a638cadb0f6a1b32637cadb0e1e1b32187ce3f061e3902636c3e31b02365a5b0ce3f16c2390248bc263122d31ae09a83ec98d31be43744c6595be166463247a5829a1e92297cb510a5e27e4212836b0c963ab21f1cb5107c5197e5a8865e88072d44201481d96a2207219dcb5106750ea65a883a8880b2d442024b6389b204fc1f58b6307d9319e26183af07e92e161d882d5026a2e12632cadf14f2170a1d8c2d5026a0ec42e484ea90db11e44364c63805a1f92389c6990e25318613388ea98bf126c2a988da98bb29e44478a5c98b704fc1338a0f00c2080262ccabf1142296209ec13d08520fca62bc68d1cfd28fe6c286850d4228fa515c4e30a9a28aa62ac0030b912a5638d8abb152a297a629c4d9040110e626e8a7504010e9621c83a505bd0eee1dd8ae698a31a5437a86ee989f2b6451d8b83146d313656c87c517ca0b7434c848a98972b8440288f30ac92ede2ad87cb0625221e71f88871c8129462bb8d8092df25bc3e98ad690af20cc2ac88688fc32b943b78bb70ef90bd65a88ef915ca1a1c6c08d9707c6387c7198e491cbe39c47438e9b17ce10c478088570d121f4432f87d70fb21f6c3ef8eef1dfe0bd22ddc7d30d3e1d4a17acf130c9a0bd428a8a510a621acc3188f0d1e1e16ec77487e097673c2478589fd176531265398b8c82ab05540ac894294f729ec4b949ed93da2b7a623c00505c1311603180dc988716bc31c49ed93da0aca2dfc0630b7d08ce11c823315e5010603a80408b0716942c14c41851e1f142544beb82122faa61fc69d0cf930f64558a58987713742618a6096a3369413d8da2813f2d4404f8b431a39027e04f8d349687349c6948b431a292ece7848bb31e15240e2f089029873099c05a81770da930de26e8a730695094632a865b05c107ee0fd825105b930d60e983c5169530ce034827704022d165a281fe986300d413b81a4916f) (ReplayFast.packedGroup 6 0x8fc1138b2a941b05445064da185ca1c846d088649ba702ac6e8c09d12dd18fe31f874e9b9f113c6e3c4931b8d373656c87c50e36216c47f8c4e90c32b643e28ae1104a200447f87170d321b9c62788608ae317cc2b84dcb8926236c2a8849a887b3a6c21e416b813605aa550c1330259230656d817715410c5e18b8ae08cb32d5471b431795ce371418b8ae5198611f432c8b5915cd1966460895f1022215c55f86589a67123c6bf4a6583de1e5233ec55310dd0c5e6618ae714ca2b8449b8479104e0c5c0eb84e916ce1fec23e895f14e610541158dc9104e1fec55f885b18f623fc699872313061a3c33e4da795b21a4c3ab8da692fb23dc4be4dc9892626dc6e3c5531415371656d81771039370e3e286bd0aaa0cca4edc8ff13b5299656c8cc315ce0c5c5708abf14e6209c3fd885b14ca260c6994dc19706122a6dfc5530a7136f60b98cd6862f2b6c05483169b771a4c3a74d5f8b2a357a6dcc69f13ce1bbc37b82e0986b05cc61a4db7828200c26dac35d04d6097a6d8c8ff1b620b726d9c27b04d636aa6d8c5590f8a0cca6d7c2f315b919f6340867c99872b9c1798adc88272b9454b8cc287cf0f9c2094d9595ca1a7c6ca4dad8d2a1df26d5cadb0e0a1f1431e4da9838a34c22c6c58d0b8505b60b682e09b4f122c5c189529b4b1d7c3a745418ffa13bc2a082dc9b4732ac1288ca88def1bd437b8af49b4305446724d2f974e2c4a1d1c689193e2c646974081814202041d143898f6a212a0b5c26b02d60e226cfc0f10cb9367671b8d3f9c9a333a69bce7d0fb517be6938d291406071464a8523000a156c4b585a90bae1f2c2f746b39a7e1acc6c08579000a34da6cdc033070a034a334c4c900d208122eac5d50cd12b2656b855b0fa62b226ccc6ff15e91f963ee8c248d5b036c06a87e500d61ab26cbc38d01b136565728aa510221f826c9cd4d1aaa1a1c69f4d9189261a2a6bacad11a0a31fc1cf8d4d0d120d4468e83df0cba33346ab86871a7e344c13b8e1f1c4238545f58d2e9a973a3474f4d33963e36220e4cd27039234a263dc5f91b11197e6a68527193e32fc32f46698cd21ce25bfc93718f62dfc3b4427584ea108a3fec5dd0ff934be6828c9f0cbe34b65148d099a5a349a66dc1711909316e6938cdb1a5120e6009800d18b5207656d81df169d103e40e840e86770cec207481f903a207a28ac33b103d102628a840887cf14541f3427184e220e266fc2711ced333e1388e74813f027c66744039b3a100a666cd33199920ae04d882a9037206c56d4b2d965a2b72607c9370f66253c1bc809d181d176e13d85da992335d456d4c8583a634ba5e8ccdf15bd19d633a8ada959f342456f40c3911a030a4b2c1eb1921255617f8ae68be317b42f8489594462592321c01f0036190a221c12f02862b3a1dfc12912a90b5e0e8889482930efc0a441fb90260b5a0dfcd4b17a1038e02780e282cb32145e8404d82ca07ea01cc02d021606fc01c804c8883110422184849b170c6c63e4d89926e2c0a286cad90e3216c43e2850c905709ac4154c518f7e31426c3c69d1721152e2a589569aff01743ca49df889e2caa403ccab1952201c4ef4d7d86360e0c4cc4b9195b216cc5c84d7b9d3e39f47454cef80c2173a630c5b113150166038805896bf05ac630465f96be197a223c4471e112bc656c8aa50f8a2bc21dec32707792a7e54f8cee877b123c1de81489aeb1f14382842c9ae736043d14d4b9a9632126b6ce7d1d0d1fe622788c50ff20b8232cc51118910f8e32c83e28cd707ac145866a9ad313745974d6782c60b7267ec2291655055667e81549acb0a843be4a2f898a28ba6afc8f70ed135762bc86868ff320243fc87709aa72b6455285b30fa62bc634f8af087bb154c38086ea87b70f6c1ee81a183462c1c0d04c29985233322e8c5d109ed33467258cd09aa31f145c34d4f80d60362415c82b0d9d32de1358171196d352e6a58d80965f0fd459783ee897b137426185c2860311b425e830087130a4412f430187120a04180481b985a206a60bc5ad182d2ec65d882dc9a971a846b147d18fa2197a403c00504a11dd657289e9100e1dd20a4c16902912df614c80fc94a3294456c4b6588623c023e8cd230fa10fae1f88b6507d522fe71f8e41110e22fa5adccd116b62df26a4cadb01520db26a1ce3319a92f7e6a1809d17bd351e1428d45941e097a6a1c0ab015210b26a0c13f08da13541f64d3f97a215dc6c04d3d80520b5265ac033196934ee214835314ad34e66cd8402874b3c241d28f0a992f04fc64b4d319a62333269bca4f087d1e960b887a49a6b283c66b4d2f82662d2a696c5231a5133567248cd0833f00cc0cf43ab86a2027c6678d5b03c21a145f28d57075619742bc478183c6079416a43ab81e20eac3c08c94965b253466a4447888e3c2a101c203165a0812695c5791aad349609981a497fb1f2c5fe4d238af21a22359cbd11b0215e458c81c48a631acc2984d219c4238ca68fc689193d346e7248cd11ce1337e5398cde9a333364002843e997b349c69481c505d2336a5e8cd571ac22f446b58cbc9a2f3a1c5f44d139b2e0f8a688c5791aae35aa02cc0590e591eb611a820a8473074426782390f59343e2378404888f111422382de99ab124c66a45458a8a1aaa686c44f136e0b842498ba71a171fd43b84a5795fe)))) (q (q (q (ReplayFast.packedGroup 6 0x14343208c01043a118c21b813f07f110de57286bd11fe12542a443f995b22b9434f8aa513ce313c15882e10776339c1f843dd95ce2b6456d817707ba02a412a43dd95b605dc1828ae5125a2b5c05a8307184d0e8e64589ec82cb2b9c3598ae115b22b9c0618b670a822b9c23c867b15c22b640618a9b1c563d0c5b38c651d4e28943468d0506a2345468e8d61013e002c1d18ee908c6194c1fc87c50e3605941fc8ad915c21ff4512886115c22894573847916ce0e8c23183f915b2030c38d813f07e210ac6328653153616845648427090a09dc3e28b6319fa0f746c68e671ba619ec7158f431e321a3468283511a2a34746b0809f001610dc6a68d591ade205c5778d39081e20dc29b846316c6399c5b383f108023ba423c8e2b1d4e0bcc70a8aab1c6e39346678841109a334c5e58bff1d3e39f4745416598fe0f7c32e8ccd1ab635bc40b8a3f16c632bc09f8e6719fa109c200842b0a06363469c840f106e14dc37f8d1302ca15e45018a4f197a124c22788051a151bfe78c8b551c6e39346678841109a334c5e58bff1d3e39f474545418a82118a359c2f315b9183622786ff07b1150654d85410e36194c52f454195ce2b6c0bb80a9060a0c1c613450384ce0f7221bc6a50c190f7656c87c502ee1e7c17b81a3189e0f7468643f995ce2b6c0bb80a9060a0c1c61343a395ce11e457080c316ce3194512854115b229cc54d8f4319861c6c54a8ab51802297417b8ad91986374c4f2898108a61c6c3e282770ff629cc54d8f190a060b942d88721144205444ff8d8d1196253c1d1806b0b12366c0698493006a282c3888553131a34321d1ce2b0cf634141a88d151a3a31fc1ef865d199a2b646b0809f1ab635bc51f800b102e35346aa8d6b0d66100c20788371a262d5471b8e4d04e21f142d88a2115a2374c3468867192a0fe46ba83a31c66335466f8841086e2cac67e8dce886f3a9c57d8e150fae1f647398e8d1d3e2ffc206843717ce3a6c73e8e86919709dc3fd8a731602366c481844f0f4e232c06985891b2127fe5738177060a0c1c69a88648a07260456c871b0f8a2a6c42f88ff1b9a156450586eb092616ac3a682a90a05279656c871b0f8a1a9417b8ad9153625d42498c43141625642a9855905c2343442f89ff0b622792661cadb0152330a2a0cad919ea29cc54d8ce10ffa260c4c088ff0a8133d656d80a915ce2b6c0bb8305060e309a670c71b14b9330e5738adb0f5207740ed886498cb319457347d592c22a8c3ea800899171fd44d24c6595c22b640618c6515b602a40bb8305060e309a632cabf0e362a6c58b8a5f0776194c2318ae69887369c6df4ae384ee2b8a284c4ef18e10ac628482b1054a0b825eacadb04d605dc5748c268b8f283c2e349e193c22f525acc463027e13641fb4aef9b0a28fc58c8da8959f253463244d5956a1edc36d440989aa33ea1e9c40907a51b963728ba70af506d60da8c8b15e12a861ae816a8b9f0c142e7499b95b61ed42f28daa93131c04374467d892619f2061c0c3076a118c20246a595b21f143828da68c1b165c2498a0b0aa60b8422785390c1a2cac1ca8d4e88a72b5c2ad896b141a25bc3018c2c81872b9c2298ae701861a94661847b03ae2a84241898903ae0c1c699886493132b9457088c515ad240e43e89028abf2b945528ce10abe124c481ca0b02cf059c39946a595ce030c23d847d15c2365456c45cf95b60d746a440c395ce114c06143178b5a18e217ac1d70829030e061831719862b9c23e85cf0d4a2d6478c8ae11b2a358c5728ae1102219ec71588f70d1a39f468283511a2a3474753809f00160bdc1798e150ee62b5c64a8ad112ca03c46c6865d199a356c0f08817103e34e441b8aab1c6e3934138883d05ea362c3d98751152d1a9657385cf15c21a9466148c592d6262217ac68d0ff6399c6678e8b1d3e2ffc20688c51a9a15dc6aa82f507f225346af48c59512165a3b9c81112d62c72352cb5908fa0bdc5728811152e25e43b9852d1b8e23122e7cae70186330c4818a7315c223dc35284e90ff6248420a8307060a23dc460822b165601ac61a848f10ca24ac57785cf15ae1f2c2ad822692072b9c061899b120528363e586bb11fe30b4621499b864e31e4642886492072b9c0618ae1198611e446087fb08fa0bdc42d830505ee30d4495886505ca01742e788ff15ae1f2c4b5855b11d113ee2ac890288ab204457040c395ce11f456c899b062e330c57380c315b22b9c18b8dc50f8a09dc23c8cc30ff611f45708dd309f60e0c18d806909920de417b8455122236841028a9b0e361ecc6e68bd31b9113ee5708ad915ce37143e28cc30ff611f427d8c79064e0bdc6d0886510b60b9c67288ff141a0b7227dcad91b8a1c6c5398ae10f8a11e43fd847d05ee0bcc22a84fb15b22b8454d8acf181e090a27dcda11b9a3724607856911e6216c56c87c51b9a23fc24982e109f61cca4cdcd9515c1030e23c8ae115122b6423e8dc50f8a1c146d38cf518f20c9c18d859709260bdc179844d10ca282c4408ce50ab2154c01a81511a1a113c4c7898d13362cac061858f13b533d656c87c515c21c146d38dd319ea0e0c1bc8a9b05ee1ecc6dfc9751b9133d65708a890b2e2b643e28ae10e0a369c544849305ee36fa2cbc59719e936fe6e48a0b181e36fa67ecad90b5623dc67e874c844f) (ReplayFast.packedGroup 6 0x26a4749457d8252050c54b857c9bff006c00b81c49bfb008400e81c49093385c4248e14910300cc4404dfb926a1ce26f0c03501a5359e45281a09857137453a8cbb17412dfe50e869115c92b0e5bf8ade91c30fcc56181a280af042402b80d88b0b18b452f4419827e1062237c58511c11066237841893b725e4531456f95c22a942b7468f85d6164a01ec03d15bd11c62388750807b13240eb8adf00d20d1c1a58b75017600f2283c0790a0d1a06347868113b5172e26c85ca8a132b6c38785088b970aec2e54b378856378230fcad70a0e16a430f47e395ca107c59b841a84eb109c24287e3050209d2144c289015209ac6158305060e284a592c79110c9119e2338b24849b09346b34925902224926fcc38106f6108a2e6c7b312d617341bc4df7857e2cba57cc289051e0a6457c8ad69beb04fc26c8b4519652d661d682df0b920afc5ac42f589d20bd24d4ce95162226a26f9c70f14ea2982561c031158526860938d890d3626845654df180ca17246574c6394261b3a3f1cc630fc617226f7c28f039937b6054849704d2283c076825e9bd71c7c147828b0d3212b20c6c18f031a034a6f4c3ad084613aa025cadf0706017c6f280d90696012c5914de785e62b726f2cadf0706017c1a34b7396e61c426f1c5ab0ec537860a084ea973301c405c49e584d22792219c433173210b259cc277027e2b8c59c819a9bbf076438d870f0bc62b626eec639022219120cfc469033d376e55f88a1162f2ea45dc8b169bb31c3c6ebca7514b9375602f8a649ba72b844af8a97102222844fa4ce19532338215ac0710a750abe15782b510d5019e033820282cb2b644eb870502c9373e56d85d718e137360bb86bf15b5371e2398477028920b61c78add0fe220b45704c2184d213240ef8c209b7f077c2648b749afb02a46be4db38d1a39a26d4cae5143a1f826d0c723091906fe0df8d1284e7149c64f8b1903890916139824504092c5658a853a89db257c2764d9d84ee30823d5c55d10d113062fd85f9092a0b7426087aa9b2b019406c482d914220b24e2c07113890c4609a83109b27017c06c4d9194ea3642341c70f05ba217c34189da9b2322845c645c595b623fc2e24d898d36276a2e5c13f0b9535c64138c1a86ff0e4c1bf4c5f88c6317a4a7cd5503c235c451f440b95ca28746ca43e388c604fc452816f03410e1e4a78386837f0f7c3f68d1d1a62355c20581bf07c5354647f8d509b0f133c5134d81860a2b9a6bac70d0d61357e56c87c713e1353e61a88648f831f042854221842a08845954c0990fa30225bec2f70e6506ae4b585a911dd067656b807716f9033e0d781aa8197032c067819c9a830eec1da8a5c9a6701745ce41c187360e5c0e04d0b857e2292680cad7192a2b440bd4cfd875a17245134bbb8d722eea3b0c7610ebd33ee57383ad08f61162359ce150d6523862d286b091332b7c44c88e091af203446b4061801a0c84030872c8c6b01e431a80fc980709ec6014b7b8e362dea67ac71b14b133b654b8c5884b32b6c0ee825899cf076412c4ae984ee2ba265fc81112d621a2236cae709021ae435a437f88da0dfa5b3c31b18791e8e3168b668cbf223c570438f80d209dc1c7457990622c7a293cc7f15ae3254568865e87c70f7c3f68d1d1a6219742bc8d931a9a149c1f18cbf0f45334e60e880693732b8451089b8992329cc648445f904e3622204c45f04fa10225cec13f1739330e03587689923217c52d4c0d892a3032645c88b15c1016616a878101320162123c24703fd1f9e03187e6991309dc6cd4c658a6e20f227ac97f09e909fe13d827e988f29e429c495192a22b72621c5d718fd304e3878a79110500f611a803d05bd303654b85f69817074c6444bbf80c602525ddc2d50bce32225d4c71b18150b463878c0c859f0b44167427f968a09fa5b7c08303fd25f6445897c96cf0bec57a4b418462340259ac7bd0db5193678c864c85b3079433942d185a20b6201ec06300792cce2d786e0962735545b78d1286af1f1c1ab4afb892a2ea20bec17d03c6052c6764aef90261b82020cad702120102443c9851665220e52f8bbb14b5208e56b8109182510fe7158837104638fc72088871c6e220c555843f145736042014a258ece311c59d49ff91fe324207bc0f715cd27b656c8aa51b0d23365558d9c87bb011416f41bd80660e1406a4165919a2b62089c5b30e9903de07b80c3111e2b8207bcae701ee223c57040f795b2059423d8ae508fa2b844f681650906305456e847b15ca2b643f48a9915c220445898ad708fa0f7438d8ab908c62d0409f81bd090211d41dd8d4105ee0fb41f8811301ee04641cb8493141615741ed8145013a06aa4f6c69f06e906ae0d5834293cb283c615447d88fa2b9a1eec16507ba11ec573498d95b609ac6a480a903b228aa2e7c3070b9d249e726827087bb0f74570486789fe093414b47158cbe1c5443348cb8cf6385a433c6a1193d21863fd84048a93118c13385488fb309dc5df472993261ca237fc929124e10b2359ce2b0cf633e22d0c2f71b910ac656c8ae515321a7c2878b0d13ce08741584549827e068a2a0ca2916323422281c7c504f636cc5c586da898f0df41cb837882cb05944478ae0886f118c09f8b3487f30bcc573416595b22b840b28ae515ce2a9434f80c308fa0f743e2871b098e)) (q (ReplayFast.packedGroup 6 0x132c56584bb09f907f61d88de704d62b843cb80ab0f161e743d0817719da30f42be8b8f14b2256c0fe893307060c1418387b3118a189c43a8ad705ba318c39743b188c609ac03d80ab02ee0eec4c2898708b230b423e8ad7176a0c1c1d88db118c62b621d8c2e50a1a284c41542b1857e0cc45b940a5814a036408483b0853b2c6460e8b5884db01a46df426388c62dfc1d882e911d103ce07980ab005a0e0c2de40f3860e03ca130c89b192103ce079826102ee01ec5bf86b908c6175c56b85dd0bc21e5c3c5879d176a11644328135187213645078bbd05622b92130cafd10ca0b9c57085dd0bc212e2079c5d715ae11242eb829d09b22b8417b80f30bca02ac2eb8ad70bba17843cb879d0f4205dc2318263075a0c74009817704c2283c51386290b4e03d414a826c8893112461c8ad88973200427784f91129112657285dd0bc21a7c5728a1d08910ac624a82b08893132c570429d95ae30e456c429b90be29d45c7426d9bf20de2131c85f162e13e467482671b6d03ce23183c10bca02ac18e85d715ae05dc079801306ba2b841e082f315ba0c7417f85e10f2e1e2c3ce826309922abc25a8a5309f233a42248c0b095a0a742d588dd11be24ba131c3c115ba0c7417f800300f61e5c055878b0f3a05dc54d845908fa11dc239826315ba05dc3e1426389862214557883909be0fec51b8975165e124c4db82c718220e741c0837b06122bcc0e3891681e72b64335829b00ee2fc4136826301e612e457984730d6924be249851c8f8700442eb8ad701561f0c03080791bd613bc44ac80b077d01ee0bb807b15ca118c67d488d87062dca2a3c5b50a8d203e1838aa0882b0f0420a45df97461cca2d3c2671a890a4e2318cfa83e70c1c235407b81562d7c03d416b88ea120457940f395ae0e5c1bc80f30bbd02061cb837b06f101ee0b5879701562b645708aa50b4e17cc2eb85ed0bd22e444f685b305ba0bfc4b5807b15c2169c0b58ad90f2e2a945c8815102ee0f3c672407b901e00041358ad90d2e2a940bb82f710ca0c1c17981f315422b7412f829300f62b7c118888d11de271c47b8b7680f70c9c0f98383065e017c4ad8aed17ee01ec07580808b4f02ac0b5817715ae0a443e14289879e123a0b5c289130e26141828307185a2b5c507816a851302ac5af82670f2e1e8456c8a99187a1b045bd85a715ae0a4456f8289015605dc12f85cb060e283a3c1c2d50d723302397cad90d3a30fc397874e8b4f02ac44a8adf05e62b7456c8a990f2e1e2c2eb83831266256c17b83050f66189c2d38ab3143a372a313cad503750a2613389790f2e1e8431384dd14c22a6456c82888c4f28244bc879701561e840bb878315be281c3138ad70bae0e0c1448a8715b232ec54c8a608f0725e43c180ab0f3a1e84360889b15b22be40e8825e8c4f282445589790f2e02ac3d08a0715ae175c497828915b22a643608a610c4e32ec6158b7500962192504c97901561e845bd8b5f15b1281e05581770522097c0ee81db10c924be1c1830515a922563cb85f90bf612546768ae0906721f45044315857e0c541a2474785fe2b9a24bc747134a01ac069436d8152125a145c801143d037e06f8add05e62b9a0c3c09d15fd058e54b8a63173629620afcbe702bb34dc74e40df9066257c5738a1d02be058c573815d05162b641b6895f02ba061c497816315ce20cc2ac80de86db15644838dee82bf2b5c2ab815e85172b6c573828b0399058e50e895f15ce20cc408816305fe21a20afc81105fe21a206fc0df118207345038ad9051e2b5c2d9815e830f22844af818715ce20cc4988161143a257c40882ff10d1061e57388331022257c582884302ba2b6c054891d127e246c54b853d030e2304562836d1ba62b6414781d90d3e22546d24b058ab2320243ac5590acd05762fd8d510a7a2afc45085fb160a20cc408895f1086057450e88748a331ef428c4d518252048c47f42cf83b21c3c0dd408f811e0b3c0fd4d2f95c216ac47b8a9b111e34bc5fd4d47875e151e16f85c91bed0c262a383090e651f0e13387c290c30b1c4304cf78ab628742524c7b92ce35c2611c4630b692dce2428d9505bd2bf61798adc89a72b745b9873685f30be456e41bb84ee134a09dc13b03760682553c1d104d22bf2278c4f115ca2a9c5704c0995be051c0ab844f111e1d1a514c15902ae2b446d18ad6933f15dc5148ad88aab0b742aa892281fb15742ad899f01f9157e04f8d0506a110a62af8adc84eb10a413a41b5836e06d21d5c1230755279605489e49807049c6c443a395be25341d145038a062b6a5b6c89118f509861308d4696af0e643d98c2309cd2bee0eb8b6c85eb0f0417a41bf96ae06fa506cd5115b519f60a9867c920704bc57d4761941a2b5a2e6c90315b90b4e4af85cc83cb0b4c3b0406183ca01824bdc7b51805235e4bd88d688bf302456e43cb9116117a1abc35715ad05f61e5817c89f71af427d438987122b6a630c89118c1165e2cb8ade89ab135456d4acf959e2b7a5dac30515cd2a7e1798ae69437286c54f488d911a33da5c7ca61176a296a4e2cb8f15b110ce2198ada86470c8c6ea437f8d76368204bc09713890a06140837e98172b646e0874e8c6b0a3c31a4a258772302a3b5c76b1449221e44d88869aff07546bf47fd91221ff267fc89119fd0e761c5839c9353) (ReplayFast.packedGroup 6 0x21ec43c81e50b221d7a2a2c54515b9089627882248a8b124c2a287f6887710ec345482d83861bca415ca511a25202668e8d30862f2b5c616831705b91a06093812b02861c8c340449795be15a41c384968f87017c39647bb9bba035a3c5c3af17e11de60bb80b504aa30e456c428385060a345794751965636ba3a4c95f10161b82397cd6f1b091c766718d1e8dcb38ac33d8d428d5f349c69486fd0e062bd2355c7bb156a0f92314c71b14c10d1e26e8cbb068d189e4f586950a5101fe03f8085034508960a88225172106460c888728bc30bfc57345bd85fe2b9a2d0c2e1134616ac3a9459d95b21f1c2d98a208b27228c599457d827e00c227ec13f1969110e4c2880d0885138e26e84c51105138623e8458897301a4629448b95b21c6c5c8423d892a058a04ac23d012910d602288e0885f04dc5a5435386a610bc21a814482db2edc0b6446795ae1f2c2f989e088931374513444185ba200427d42419a52349c6bb8d7904821de4291443b97461aaa20acced15c90e4e1c98466880f16d42a3801f16e50fc641884ec876304dc00a8781098a01121abcad712d60d5a10ec74f043a19e21c0cae702ee2dfa1bdc2f315cd0cfe56b855b047d0cc62458a450e910c865078b4e8633137426c84c515be225c4414311901223ec3a8430393fa36b2043c087194d0bf64678919065a138217ccae5154a20443be42e395ae156c4b587d30b6618ea158c1df08750abe0358069190e1ac2131c39b028908be2208144843f2b6434c87c51346302a10dc13507660fc20feca890eb6243c50282fa83e31b9457040f38b26000c4d44097851e1f14271406588ca11f422c4055815603cc0f88ae500aa17b42f08ad7070607f4570809702ee02ac02a82e30bf617b456b85e104d6019456c87a1162e22ac4ad83051bd907f623183ad0b6a190c5b940658d9e1e440f4886480ab025c57087970f161e8402a8ad91536019458b84f905ce1a6433c80790d522192032c1f115ca03cc23183ad043e01ec02a8ad915c207c457282ff00ca2b242eb878b0f2e1e740bb8b7f189e0eb423180ab05d208bc5a982c115ba0bdc6e484930f66282c183855d1702092c14a82850436118c1c0837b067e2d746f4813503f9086e608846b026a086a117c46303e22d8c572421f8b9204fc275421b977a1ad20fecb9910c9029615f8427195d01960bb807b03e22b9417f8b7f15c20154079879701561e2c3ce8383050201941c183ad08c616d45b9801f057e12c46f884cd01b2371c35a406595b22a6c56b84530ab625ac2d980011016229c37588ef0e9a189c0c082af1345015602a85f318722b5a02ac1f115ca08bc23183ad03fa0e0c13582ff012e07c45728ae101e601ec3cb80ab0f3a1e840bb806503fa09ac17f8055063a029442f85e9164a2b5a052c319063a0e0c0f88ae501e602ac61180a503e22b9457080f300f61e2c3ce81770ab625ac17b830704c5029656b80a5056237c202ac1fd070609ac17f809703e22b9457080f300f61e5c055878b0f3a1e840bb895b18220bdc182830714261b3c12f8ad7050617a42ad829b04c6116402f80550eca0a0406c821f0436204c0758aea80cb2e3c26e8a750b3a151c00f82e900ca2dfc5b98d9b15ae2b744b58bb70b4108be13580691be907f62eb8c3915ad025e0f88ae5012e07ac2748414812f05dc04b817705c617b42fd85e115ae362c1828dec812f025c2f485f90bba2b5c6c58305060e37b204bc09715b207f457087970f3a08bc16e82f90fe2200442d42f98d5e2b72178c975092508be6748bf50282308204bc1f115ca0f0407980ab02ee308c23184c30a8e007c04b81f115ca0f0426180f308c6151c1748ae100f61e5c055878b0f3a05dc2eb82ff15ae0bcc18d8add16fe0bdc6278dc909261ecc6088a0b060a0c1c1c0837b0aba0d745c085c1052a0a1426f8af308e61ad204bc26b05020bc41178d7d0be60bf41818ad706ba2dcc12f838d052a0a1450c8de918ce04d419880970d8508be0f88ae50782130c07984630a8e0ba4570807b0f2e1e2c3ce817716fe0bdc6278dc905f21ecc4b58d8b15ad07f60f88ae503fa07ac274831b0b8107f657087970f162b64117874704d62b8403d87970f161e740bb81fd060e05dc18885e10bba217a188c3110bf217ec42f43119b160c146f641fd96fe313c17c830703f908be56b85f30bda17a42d98d7d07060c6c17982f71536304456e855b17222884117869909261c7217cc1f115ca0f0426180f308c6151c174817716fe09ac57080ab0bca257c17b8dc905e107f617b8ad91b160bcc18287b315ba0d746e48a9b12ea2f4c33441f187062b8425c83b103fa0ed4231817705f207c4660813502a213ac2038b9285f302ac13581fd089212e4570817705f20aec3138311001a2192188c32105aa0d74197825f0b8201e410f8af085f30ed4231840485e3130c56e803305820c4417c82f0897311240fe8ae10f2e1e8425c8979089207f457087970f3a1e842f985f90bf6364456b8c2112ca050456c8c3f105a2c7a25cca9d12f22a5c0bb8d7d16ce0c1418388c512b637b456b444983fa2b8403d87970f161e742eb85e505fe2b5c1798d8b12ca2b7417b8a1d0f66313c586850f043a37220fecae1152e1e5c3d0846303fa2a5c2f085dd092a15f45c78a1d05ba300c34d89a10282))) (q (q (ReplayFast.packedGroup 6 0x287e7278cde84e3393c138482196aa20824fdcb551c7127ae555882093632aac71c44039b06100a4d3cd831a25157e2af8d589287157c6ad400b8abe002a04fc09f1ab11a2604f8d5a8d0f027c005439f873e1a1a330c39f0d110f7e1cf8d56855f0f7c33040f181e219820dacd530369048e09182ae875704bc1d541f5877607d249dc013143d1c2e49d8ae6862b0c5456f428b82860a2a10fc70b043d155661685549207050c60148d7904e2db2067c987019d227e5228ae68e9327ac56e466782e6250a0a5c14b0ccd189e44f8748887710ec56e442f8c4e2b921a3ca73068d074e0e9842e86230c445704393950a2f1a181c30315c90986097826084fb09f41c948ad97262b92451c3af15f519f60a3867c8b0722442c14279815e09e22b6c56d15ad21a609489028fdb11f4451468193061a022c9cae112c6164a1d8c00f0761023e058808e8f2b209446b44fb905213ea383c70718c105b610c816c8f07209c581476f9886325228dc51b15c11cbe4bc8ce08d8722a45c446b3902e1aca2a6c26b0a990cee69c833a8d67245c19d45cd95b2358c2bb88188b7703c43f6457b95b2358c2bb872e89832b646b086a10e5d11c62d98aa50b75111624280dc88272b84408847088231374262832a878f223c57042c58d761f2c67b42b38d662b7213cc31d19dd08ae1e38cad01ad086e23e847b099507d61d681cb097501860088060839709e420940cf8d362e4a066c4f715ea285443940c992422aba061cb4b15ce2b841628ae70f2a15e457381cb05fe02ac1da846304361ecc17b8ae112d62b5c6c58adf15aa1e543618a1d169620445da845905e60c1c43280c315ba04d41638887034203242318adf01860b1c1da8ae10932129c3c1815108221f843be83f313f6111418184c10af6165c33e40c986f20e742b4822b0566173447981f505c20b740b08cdd019e032406688ac858b22ac45088a7111e13e46168adf02c2287456b82f318fa2d5c56e421b85ee2b545738b4b0f2a0bfc57088110dc207dc50e846310d226ec0b08695092a0b741ba8acb058a10ac4d382c704362192361ca33147228d426e8463076a362c56f8bc11892194c64780bd098215e60b98864898309dc09f8463076a2ba447083b110c90b1609482f71205072e5738b4b076a2b843ca8ad5157e17e42fd895f163e15e426084950002072c0ec870f0376131409f82c515bd072e0e5846311da13841638ae1102213744d88c6b0ede1b0c34a89bb832226ea5a5c2e715ce1e54432457b95c2223c170844f181208542bd4b3380d213245974b1586861ecc58a4b2f83c62e823cac32715c2004c00680ab15ce01743c082d900f218ac3ca882f15ad2c96009800d0f0234ca582c069174105a609a816918d6342c0d04afd811216da2facbd70bea2c3a114c21504521d322efc4930bbe15123b7c4e113c61dbc21583f495f32b2447048fd8fba23f2578ca1d1b612bb6476878295ab2a5c5704ac9817a0fb2039c1d71459016e02d8073063a07a405c4ac5803e005c134823500c60744353438995b623fc1c44aa18ff636ba54ec88f15360caa529c5f3157e31ea481c14309f2240a528c6db171618f2522c46302de1ad251fc46508c21cda0aece690fba057250fc92b1b251a5e34b82f8832306444344a19904e3722467cad90e0a1f1c4674a1396b63352504c6bf0d69281e26483c109691f5e66a8cd119621f5a502cad90fa61a6414b49fd91522c5a4f6c05d191127ae4a6845e93cb2a5c6ec49e185ee0bfc17988db15b9268626e84c3065525ee18e8a7315bd236e249849b143a154c46d4943879e335a2f1c2770bc524ee35c893a8bb301a42ec4895953613fc52c482f85ee0bfc3b9476785e62b9a345c76704762b62302c88f05a117ae22789a48b87118c44a42b395be170c06140fb9a0a03ea158c06904f7042c01680dc839b0ac456d40fb856630a413d8ae1111e2b7c1c188ab0bd603c4649809d15ce0de407d81cc8bb7156c3e9875e856709ec570888f15be22a445388ab0bd630a40788c9315ce1f2c0348383013a1814308837901de176c2ad8add0ebe110456c82e71afe219213fca0f0ce509ee302861106a22b9c4178d151a3a34c43458a4f140637fc57087b50f96187430c827b04fe06ec0348df509b207644bd89a115b109fe09f846315be0acc22784dd0c8a0eb41dc8daf15ca250c46285a90d8618ac02e827e8d1723040e6828f15c22b642d9855b0d1526863b581139536044a498cbd11b5d170e16385c2905f0bfc2ad82f702de118c67d8b7f105e2b92418c13f034120be65f8ae08e770a444f2464595be185439d82c70ca517ae32285eb157e2b9c4f58ada8bd718643228ae713d624c44188adb1b5e20bc4d085110bd62b82498c60513c21874498896315c127ae61480f11872324a4f0c8a115c1259e0848c448c8b181456c87d30c22259c2ad86450b662b824e3c2f315b9268656d85110b8915360bb854c922f253c69c48fb83c228fc6b78d031ac106ae47b81aa9147157418584e6912f11cc23b8af2912b0ed44304309858e0c22103c13900fe081a42bcce30d11199e0a886670dcd1a3e34789a8906b204450e88569043208441a8cb11c6d145e28b8ad6910b287460f465d87be19723fbc7fd08811d7e2d9868b92d61912301c2c707d9164635d860283cb) (ReplayFast.packedGroup 6 0x236601a843a8dbf217c54e46838dbe156434148c98e1e27f414d45df95ce11ec1d6889e8b4b2a642ef4393927e0e4a2c3c5a50b0e35d2448cc9f0565201e55488a48cef19dc56b47e19bfa201a386cae10e1a2b944088a97143a1b7c3f045a3979a168a386cae7078211ec44f470b8b1e224459543af875e1c2a371ca9718b91b664bc84f913c9168e2d182dc8d871f5c738421b84360b9457386c307722192361cae715c217743618ad90dc61c3417287b510ca04d446486d90c7921c668e8b4a8293052443247b995b22a9448c437593ae302a10dc7b915ca2874570821b130e2614220421b8dbe0dd20e5cae5113e287457284950396086a12ec25d1ac91fc623e848310e51ee660a8adc890f358c2438ad8825b04cc096478b8152097a3bfc70f157e36423bec27917751c2e18d870a8e6f39a469f470b89862fc2360c2c70582134a33accd5143d0f963da8ab514e20f92066cae110220334535875b120215fc1658de305c100ae2f2802a83d72b7c44781ea80572afc01544a78cb2129a335ce1f0cd5121e69584868cdf34ac6ae466b93f62d7a318c4950d8117ae5e689408bbf25e46f945318a623c6431841a58bbe2b720b2c96912b2059203acad700ea042429d40af904a1fc2011cae700462dea015c8a11281008e56b8ae7004605cc0578864801325a400440238046009c0d2819b167a2b9a013c027006e0402011c023005604022b2c2d511da2ba228bc7cb0a2d137e2e4877c89732b646b185770fa112c65ad8ada894f34fc57b8a32893f15dc58944879ad611962bb8c6c88a335345aa415d82ba2f9a226c4e509be2bca20ac3bb075a1052202c68d1cfe3a1a1fac101175e041209ec13d09610fbe56d85f30ce90cbe0348b6a85172b9c008800f02e61c2a0f5cc4715bd04ee231813a82cf13046a6894e8287387c4d840b384ee04fc231816f034d023e095812711b2240a029c06b0c3608aa028c05105e62b744128ae10fe2202c453841b15ca0f0409784c501661fbc1458a350286127c18d84a7064e0fd40f58ad91a5e124c28e83270636131457283c102ce00d4388846510ca2e5c09b808f00a62d720b3cae112d62b5c193831b098a2b941e081670716061c432810b021204dc2e483ef07e6023c1974167947e31e4571414385e62b7402880b308362b944518ad91a5e124c57088a710162dbc56b812f051628d452087ef098a20943f883c10252050c04e81670a3a0e745808a3f0e662cfc4888405027a00d46478277173a02f4243432f889a107a0b3cae107060b4c2b289b510e222d40b340b380a22b8440588a705e62b74412841b15ca2b7c18d82f515b22a6c1c182d313ea124c28e405185e6106c5728051058e2b744128ae10fe20f0447e405195c2229c1798add104a202c3bf8a5500a21fc420d8ae501662b6c5708ae50932129c193832f06360c9c24c849f15ca0f040f5432f95b21f143498c0b053e0cbc43240b394aa290456d88250fe2000426288a315b2357c3e2869315ae28846058079053e2444197886501660b621aec7b915bd0cbe34987c5078205f409b83631b9a118c5ae41eb95ca21940e9813708a2014c04783ec80a30bcc56e882515c21fc420d8ae5078200040f584c515c2229c4058b6f15ae02d454d82f315ba20943f8841b15ca0004097805115c2229c4058b6f15ae02d454d82f315ba2094000831b07060b4c37089f500f20c1c1ae832f10ca061425c85eb00020c1c1ae82f315ba2094405841b15ca0f0418d8bf107060b4c38486a51722094a2f5c4930a3912e613484b880a32b7c3f7828b14aa28d4028826902ee19ac0bb83c108c61ad418385eb06ba04d45de45eb812e254c59289f880a32b7c6978b6f15ae2b74249851d02ee01420f5cad903d61314231878b064e2da21facadf0e9217aa028cadd09262b7c5708ae507821cdc607849f094e0c1c3378add092602d4028839d07ea1cca39bcadf15ba1cdc2b480650cfa113a1fac03518bd014656f8ae115ba2b941e0849f08c61ad423e8bbd0cfa3434028842b01c2023c1fa4b91851e14746d3849296df2b844b58a8e96d321940c2813716bb2ef422c456f95c225ac2b7494192821e0a331ce210cc51e565ae8ae08837106c57088a716d20b1c1798add0f2a23f25b4cae105ee21a247ec4630809144e54c851288372b9c1da415d91fa057220bcae5082e2da420d46778f8e19da044c08916dd216e50e8c9a8fe31fc442d416d95ae156c0b68516970325345e84b7b88c600c2187c30f17b52dde1798adc96eb34141574067846e019a5b6c4111a652a1668a8a8496bf34fc5198cb11c6515f6133857c968705dc133825e8b1b2b7c44e858c8bff118c2ff47138d761c4a4fcc86515cd1df61d68cae8c9f2b943be830313f10abe1578d31199a2d0c32e456d95c216cc02140d395ae034c06e85d70c9e15b25aec95f13752d6e0618c6e96ab357463689a716a715dc55547b987061ee2591c34b150e2c8a5a5ca831a612c0e27c816295f71364619460d91ea1bdc30649058d120782480c2fb120a24041704ad589d2075c503404395c225ac0214a1992be2862555cd611a45158656c87c50cf108ce57982330ac103c60788d31199a2d0c6cf4a858b7634746668a459a0a367a51ccd0507bd1ace40a86b286771a1c344881703c20cea519ce4f199d)) (q (ReplayFast.packedGroup 6 0xe60f7807515c2204401c8abf11422a5c06f80b715be0bdc5738b77157e22842b8881112be05bc23186b50fe220ec43480df0636041c4c3814e816f164c11e4039816e01d456f82f715ce05bc09d846303de2b84408895f15ae2afc450870f0eba0e0c04e86b50bbe2ddc18386490fe2005c43f8169007211ac5b98165082507be57281ef075a2b9a0f7cae515ce05bc231847b0d69072e2798584838320442b74119823226ea0dacd39119906ce2f285ea82cb0d641a4407580ea0bfc573407595c2205403a8ae7118a2dda0a7cae7060e0bdc2ef896b10222a5c56f89a10ad61b842d7814f143a33240e589ba829f118c0b78adf07061ae402f8de5069a0c541ea835f1acd041e4b58a7f0a4901d6083881515c22b9c3878a9700ea31741dd816f113e118c0d98830829301944c7407580ea2b5c56f8ae7060a0c1c3be410780ea205460a8add15ce0ed456b809d02de05241808a1d113e116c03b832703de041c24084b7028901d657088151aa62b840a7807515b2181456b8ae7060a203c40a80c308361c1c4ff414f95ae2b9c56f838305fe01d440a8ae115b22a9438280b7060e177c0b7814f15be0a04231816f07060eec35c8c3b16ce017c6f28c7d069a0f5415f81a1114a0d6c0e0414f829e287423182f315ba0bdc4088adf15b22a940b28119027e13aa0b2c81110e606d4249414f92d205940a782d314e20c7c44141b590222b7c1c18ad9154a16ac2488763121201a41a6407595c201d440a895510222b6456b809d154a1c1457382f705e62b744478a790f8a35041788a1d113e21cc3d981b480eb21144aa8ab515762b7c40a8ae115ce177c0b28a1d00e9059605b8ae708c6177c14082f315ba0c1c17b8ad70706205457089551022027456c8aa50e0a1ecc169831d063e11ac35c846d026a116c50e84eb045e0464587807903e2064406c821b10de059443d85190925064619c833518d501d61798add05ee204456c870510e6064443c82f10f7a223403a89f70d2d21160b78ae690671c2c1f3481990aa1eb42908ef88f573bb43d548179c5620dc46589ea902b177c57247eb895e0b823e7c80b151d183e56e8e150c1d109610c84b28843108474e84248f83347466644318862214a3dcc4311e051eb65e588528f572f2c78147819d1a3a823bfce8b10891a1e34388188e97205440c47458d0e205a005c00b102d1d0e7a188588e1b3d0c3f5470b9e861f3a066c06b0d6101d654c80cc8083010403a41b5836a2b82306c00f1a6904ae478860c81930f0406441238256048a062c0c515b51b963828a32852705bc14946838e162b7a20ac3b50829145e28b8ad6865f0cbc56f467197022b7a289c51315c9199e008893a8c4f294456d439f87be0e7a067c0cf15c9078e0f186668767189c57041d38766074a130c12904c1129e253890087bf0abc1ef44758dca107203ac82300ea1ecc3d543db863a2ab21e6c46b05a50a660318298877b1f1c2eb84748533075c26287ac809f013c585410795ae041c587855d16ad038640980e0816f02dc57342898e8a1d0c0f841978a6e21020a7c7b312be362a096c833136d03163d887c0816f0bfc05b812d018a2b5c4628ae0825b2b942ef410392d6139a062ca9f15b902de57080b70e961c3c6008ae50bbd02de5708197013a0a646d780b7060e0a2434183cd00ee29941e08ae505fe03142b340b79b5e065c1838299013a2b8417f80b70e1a04b4432848f00ee29942b380c58f6625ac16980c5020502de1828197060e0274572847b029e13a433880b7077a0f6a3a5c09d15c22b7c2ef8ae50d061e043a589030efe22ac4998c7d0f66159a3c0c2f315b91d2e1c1831b05fe0b4c2b346e589e22bbc3f146139a0a03c41578c9518fe126e1518388832f2b8456c81970936184c302ca9b0c09184e56c8ae1081611ec1e0889e89370bfc5708ad90936065c2d2870d15be0c6c1c182d305e6159c56e449b95ca177a0cbcae115b2065c56b861312d62a94382859d119e27820cbc2ff15b22b842058ae10c26126c56c870518021c3417981970f8a2b620cbcad90e0a2a944ba87b915ba0bc43fc87fb05ee1b94505896912b228544e983751422252c0cb449b95b22b8424d840a85e32b6455287b905e1126e56f83830c262b643828ae10936240c45582d30dca1f1456c46e595b22a943dc897513c1126e55f8adf07060bfc04e8ae115b2184c552870505e60c6c6c5870d15ba0bdc1698b57060e0c1424d89d30c421d2c03c832f0f020b641f488e510c9184e57285de86eb2b6438283748c1f387c3728e70834b184c30781a4900f2a444ba468f8b621b820f6c9b10d1d04b60f6812c8c932b84572821b124911d62a886490ebd0596505887b10fa20442738ad90f7205942d58a3e88b7116c23a845887b70eb40b7814f11662abc576880707b5173600585cc919b385456e8e2b0cf62332520cc7f1a010e4e55b83928fa335843e8488d8f9213da00ec801147d005e00f801d002e02744464a3f8926326417049019c5619644804a358f8e0c5a3f0cd6b07be1f846954a139c4238cc5094a338f622cd24fecd790d1635da4f2c021003e0c3a4d8c14702a622fa4a0c15902b622fa00cc01700320c3a48ccadf089e1c2a341cae11232229c454868292331c34570890315ca177a481c97913c9240669f88cb0cd5) (ReplayFast.packedGroup 6 0x2b5c1708a3f000a157467841e9943a204448c88d30aa6139a0f3cae705fe2b840f38adf111e29e42a68ad915ce02a40bf86390b2e09ac0bb838103d21b3c12f82f715ae0a3c2ad896b020623a440587608c731d9c56e41e795c22b6457381e70c72231456b83db04d61e44432479590222a5c50e887509f226ea3b2c8a10f2918e61798adc83cf2b643b28d0315ce153402a8ae515b202a456b87cb0ab625ac31c807903ce07a44fc831d0f851d960bb8ae68a9b2b6457380a90a99194650181548277194409d461780d6185c6f042ad900a0ab2070c0e10ec91e067338adf0fba1e045ff8535184a251a2c2c5b3153627621cfcc6d0b0a0e7c63644bd858e12f21cfc46511260e7a4becadf149e1abc540853892c3118c09f8af9144d151e08581090a8d201e56c8d09100e1aba3f0c7e11055224e5148d08908b32541efcd0507bd1f863f08a031a211e660ec87990f51055e0ad815702a61f4c3064815951224dc3fd897c8ed338ac545462595ba124c312898f0aa6224a12cc769102a2caa0aaca4f02aa316a0f7c84d03dd05fe573817f007202a412c8b4f03b62192202cd4b080a1e023f0cc9301e21f8456b47ad9536211212dcadb04ce05dc12d41ef99421eb40f7487f9c56196443f40199a36006464f493b97fe346c4b048338a6e3a1c4e5884d17d210f43d5883283df228c38681ee9067251c4198ef90a410f4e5b288550e8624ec1e949619d0e2fa4206894692ab228c3854833886220ca4a3cb6510aa1d0c1f3893b8e162496451864d124a29da49ccadb0e1e373a419c743114620ca499cbff124f3284451492586b63ba2005c8e50015244e2af800a9213250c00548e596ea250a467c8711285119633784651556269a00cc9e5003233623a9c9cb0dc21a343a948cb92c2286a45ecd6315b215dc343416d95ae25ac0b6483592be20d243fce2b10fe20f44658a8a8faf38ac69087d686830d0473448738cc61b0a138c87318ae09c2459c6af1226316a248ce2b092120b641686e6914b148477c8a768df7113c37d812a8faf19d446587d6901f346c46586c28ea739a468d460d93460b8434987528a8328ac2a0840286ab35341aa448195ca12044074359825204bc1ac4171802a05c43064871950a16ec438464d9e261932386cf110e19228e788864c911b3bbc77f488b9c4227ea3a1cf190e85199678c86648eff249c3bf427184e21dfa29bc5370efd20f6493883c90ff09c441e4841924e2102439c27110811a1669586848faf1f5c50f486799aa39ca1eac3d515c1116e22d8ae688ab1154572435590ce0d5238fc71f15c9114643384508f4b0bfc5734107820e2b820f3c1e70f491b963728ada90d30bbc56e486796ea28e2431c40f102d216669c86b3102d1c766a68be116321c722eac8f112b2251c2ea4853846213bc5d846099a4e34a40e48608884339f421048458e12375a41dca790e1208ba418ccbd0e290b2e16584f683d3079c0f489f888ab287422a842e8cff19fc1bf4815858e35a2228ca8308a106d64a781b48f731ee452c480f90222a5c2318a1d03ea0c0c09f84ea85472cdc4f1429388c61ed456b85d70f96231457283ad05260a8c23e83811412142a151cad70ab61f2c2eb82a312d6040c402880b11fe05b23f8c9e919791aae5368a110d551fae3fe85008f9f29cc54e46d98a0a1b623deca9712f229cc447832a8f732ee452f46a395be29cc351477d95b2229c43384f887bf0f7c6b5415f97d236cc0af47638e1e2b643e28ab28ebb02bc27d871309f2218c2204741943a3c2c5ee89bf0cf91cfe56c85ab0eb22712394cadf129a07aa38fc8110d2a2a5c6d446f382ee37345c3415f8fba057a370cd6d0f011b7e51a8ad68d171a2c533469795be0f1c338468f91fe1bca324cad712c624e21d1c3a315bd0e663d9839913751816570896b114e1f3a301c725115229621eacad9153613e41ea87ea8227044c56c45eb95b21f1427d857c8383070457045938a2230322c2cbe1073d15f656c82dd17ca1a6460545258a4a2b622b8c46109bd07b600c81ec8adf0bfc573452d806e066a21ac3b511fa323c05e8463027e13140ef817704ce10d2012c0790049149638f8a048a33136445e43019a9a2dd46aa8d151a0a1974180440394562d4c201450194e61b7a279c969143512de451832715ce30d44324491942639c2241c6030e9112065728a1d12f214b20e9c18303a511b634a8c688747113c1d1445d9dde1ee222dc45d112e1162226c6810d261c8416e420782ee099c26c8463040e05dc133813f0afa01145ac4417889a281a1aac3551a0a0e7a20accb915ad0f560ac814715b22b8454d84f90b56090c5d3850086bf265c394435b8a422f8a1accae5101a2b9424a8ae5143a144a1aac46506010d3654d8a1d10221a7c24a89e286930ee443243399022287417b867c862b2b64572869f143a0c5219ac55313110c5628684ca860335846b58ad918da15045aa422f953608ba0f0c94303c108be4478a5e825b25ac096421b88d637920f7c70b07cd05a646689ca82cb2b8454d868e82770d5417040758846105a01cc07515c200e4445813b02ca2b8409d80750072305456e8abf0796030a0b2cabf1825053e39f87410dc104ee57285de816f2afc302403980ea2b8401c8ae7082a1c3a01cc03915ce05bc23184830d69))))) (q (q (q (ReplayFast.packedGroup 6 0x9dc01982b880e7228c452864c80df31fc38a841319f101b63a380b715b601cc56c87c50e0a0d0c413895f15ce01b417888110a3901b6572895f00e602dc56d86a515b21f141a1806d0be616cc2ad896f1bba02740378ad9016e2b6c2f9896f013a0d0c1c980d508660d3c1c1889881ab02dc56d834307262b642f9896f013a257c2ad87c50b66377441386a50e0a0fbc4cd85030c4e1bfc55e891b037a1ab43d88035087613dc548832c80df01bc35f86bd0d7610cc3488bcd0b0e2862037cad908c62b6c2f9896f07821f1438283ef1336140c31386ff156e2af448d87b104b22dfc0b9836710ca036403780d500ae01ac0c585c907d501b61a180b715b601b41bd83cb157d0dee0368ad715ca0f044af8343104e01cc05b8adb0d4a2b643e2870515be0e0c2318a9b0e7e2864249847d16f22dfc504837b096605e40b98915060a266c28180030896246c46c82ca89631a9456c87c50e0a275c57a857d1522202c39f892e869f257c1a18827016e2b6c3528ad90f8a1c1435e86bb08662f342c3858b0b62286424980cd1446285c369851d01b20dd42b088d5022237ea12cc95f104e1a9456c87051432051c0ac873f043e2a4427b8a0b0a3a156440585a280db2b5c04e8ae5078201cc05b8adb0d4a2b643e2870506862e2c2f285f90bf624a448e84330a061b9431387b7069e288c50b84b106ce0c141ec85fd00da118c5bf88ed00ae17241658ac304b21fbc395857c89632b5c04e8adf016e2b6c2f2807315b21c141a185f90866140c639838317161b943e286270f6e0d3c48e8ae50782209c35284630986101c54d8b7f0e7e0dec0bc8173060a124c46c844a859716d426182ca80db0d0c41387fb102a301c2498c7500d910ce4af882715b21f1438288ff101614743108c0b0da61b44276434f8bf617e45c5895f104e1a9456c870514321f5439f85ab0eb22a4462684f70c950b2e00b8d4680e72b9c57080b7068601cc165882712be2b6c56f853085972b9425b4073868602dc56d82ff104e257c03986bd0d7610cc5d288110da2147455f8bcd15b60d3c18d870f09622a5c3d884db01920b2a219c31b15aa2b92039c073016e2b6c25e80c308662afa25ec31b15aa2b921f5c3f3097a0faa039c2ff00e516862538cb11a7d01ce0398ae088270e3c70a4073816e2b6c1a180730f7e20445d286dd104e257c28e84b70f9a0b2e408895f143a2b6c55f84b11142104c29487b7059514c655f80c3183511c659e819a80e70dcc57283c109d201ca1d7cad90d42358405b8adb007234546c68c95108a31b45458d05075d0f6e3828bd8875f358456c8d1b0d8627944a08830869f2af4465434395ba0bcc573430d8e860c320c3c665030d057e0af8ae0830f14c41f34087806602741c282771a1e13144b3818703360af404383f2861b25541f342c3816e2b6c01c8d151a0a324c6cf8a851b1a358c3f0426b9a42014e439830d1a35001656f844f05c22cac002848500a5099656f844f05c22cac24b82c30c2e00cc4c7424b95be26fc0aa423f95ae156c570896b11d216a411f81f083df087431241eb926e079e4508b1f0f0505fe227865707b105a613287f282af165c09640fd95361c242d98156816f2b9c17f8ae115ce05dc5da80fd15ae079c0b48757016e1a7c13580a9154a26343828641060e318a07ec1e702d21d5c05b8ae702ee05fc44280fd08e22b820b4cae103ce02dc54c870907f22b740b48ae702ee2ed450e869f015209ac04b881105ee0c1c33e8c630b422c34287821d0e420bc46518755136e0d3424a895912d223744f7862d0afe0d3c52e8ab50b9d05a605b8ad702d2231457041699b5e2b9a07ec1d90f26352205bc1e715ce05dc0bf80a904d6025c4dd80b7070205a407e8ad712ca1a94570416995ce02dc054830705ee0e040b4876715ba01445708adf078e29e42cb84931b92282c2a9855903d6246416e8cc5073903b656e849302ee09ac054837918220bdc18283071b9236d403280ed13e6263a0b4cae515ce02dc0f389bb0e0a1d9c56e8177015209ac04b838306360e041d782f715c22a6c6d38c110e7e372207ec6930ab61ba437c8548816f02dc4dd826b015203f457381770daa1a9457040fd9376079c07e8adf0d9e2b8207ec0b7137603f43528ae081fb0f6c57040b795c2092c56f8a791cce079c4dd870515ca1d9c56e867b1c2a3bec573817702fe02a413580971c561a8468a8a9b016e1b3c41d888f0d1a3a9c55d8ab50b2e124c07e8adf10761e84383879f111e29e405487130ff61404400855912ae26c429e40fd9dd20e0429082f7025a282c6e48c950aa61ecc4ac8a85119e07ac394844f121223ec63f8b2b103e34040298837021239f40f8807901fa31944038d6103de34445ff8a2b02d1092e5708ae50ece2b740f389bb0e0a2a6c1ed873f09262b9c02a896f070605dc13580a908c60e041d682f70d6a04b45058dc9060e15742a985590f660b4c17088ab08d60014173813504962b7405787ad05ba264c2d886b10c2e26ca125c5b509d612141ff8343049633021edc1e715ce26ec02a896f04d60f6c3c88864937f251435749bb95ce02a45da8bd4936300d42278496932f2a2c49dcadd0cf6319446689cb12752626570831192b20c42449cadf14f2223c2cb896b0b091b3e4b787a1107518e61798ae68a9b) (q (ReplayFast.packedGroup 6 0x77c57383b5037a02d462082690376118c64b8a2f15be21845e983c70ffe2eac58082f305fe0a441c3894d02a603b2148c8f315b21a2c6dd844e82eb2b7405b8269196e13f4699817510d20b520a5cd0302ee2b9a091c325064e048c0c28ae6824716f440e8d03016a10bc20f82f7064e003c1e48ad915c20c6c56f832908662b9c1798add015e126438d8d2f02461a44173884f05220a3c6818ae10296313c6e4843b174e19f2004cabb14460022091c71b016e1e7447f85b102462cba004caa3001110ee56c8ae105ba2f942d88a3b0875052e2ac814b19c910ee56f8ae1089e16c40f88a9a88672b9c05b8434883f340c20f8ad8885f0c9c4328ae6883f2b8405b840b086a2b9a209c40719e90f0e61589da852f02dc6a68ad91a06324c2dd809f0af615dc6b182691456265405488eb1509098656c8261186a2b92130c2690f222b5c4178ae083071e5c1308c2c810b060c0ed8085169d095e4a78858829b101c314408588262b9420f8269010a104c0c180a904ae076c572814d0022003c2098ae50786076c0a88dbc829b10bc0a6829715c110be008800f15ca0f0c6de441f8022003c1e181830e36321456c413194e62ca4602408595be0dc40428adf08262b9456b841f0306004400783c31a062b64203871b03b6026c134825f051e04c45398a9514ba1ee455a87a10f3e2b6438d840701362b7c53981db05ce09a45708d2f19ae0544390874f06c6200442f82a9053e152c09580050d45107e00780150e75021656e81830109104e56f87bd15c10216234888080fb01f4042440795362b821f9ca9b15c10fbe1908ada87d7267c62d42bb816e2b7c1ae81bb0576283a1f0cadf05760d721e7c0b703b62c1209cc13902ee13642a48085810a07fa1e5c9fd19a50ebe0ed8c5286eb38ac1ba42a7854e15ca1c9c6870e8a1a846a6809e81a3238c225839301a10e7e13b8305005a22c457f8865072723b401b8d2486f709dc016852d15fd0dd670a8837132d0d6e01a827708e230c21a7c6bf0fb100ce234803303350c8e1e188ed00c90c5e485890d18b50bd6031810901ad0bc65f585708597118c571429995ca11dc1d682991a76361c6e3429995ca0eb469d80d908922c0213fc4d919f9096604e838301ad035601988b101a907f6682839e837b2a6c570418b851e1f1436b40d384d2003413f805d00f2034a0c3c5cb0ac905562628b248107020c57e40bd95be0e0c1974087991e02f447e4039816e00e456d406d95c202dc56d806d010e032656b855b15b20d5c2f6896b0f9601442928316810f0d0c0368ae115ae231457284b680db02dc56d8039010e1f143828ae1153601440c58d2f00da054c0ad86a50c1a16c40de84b715c901b60368ea702aa3ba473e8ae103161a341a1867b1c5602dc56d803900a20ae44848d8d05e6385428a8837010e2a6c69780c91cce319442683c712861a84568818714f20f1c56d87c50e0a2874061870715e223fc24689e71b561cd44ef418795ca3bec0c384b715c9061e29088511ac2130469c88cd13962ffc65088a3030e3c3453b8be91d0e346c5458c6d0b862b3c63f88450a4a0a620dec67f15e103262318343076a0f1c036809d15c202dc56d8d8b07060c6c26182f70f6607f435280c9037907f646d897315ca000c203813f090505561a1867b1c5602dc56d80391a2a2b840368051057224246c682f31c2a145441b818b078e021c697868d12862a6c5688e7d1d4e0d6c3ae871318fe055405b8adb00720d0c0438ae10eba102c231818b076a0f1c6978a9b0f8a1c14036809d1b160e0c17a82f70f660e6c1cb86a512e6372413a84930aa611f45118a170cda28240a884d506c60dd45f985b9059505567338c6502aa2b8425b840a82ab358435284c104b2055414c8d391df632541d788cd1d0e272c5f48bff16ca103442a88a3030e3c3444687df0fb60acc682871482ab2b845278c5b02aa26d40fe894b12d2092a165c9450e710a664498c17185a2d0447f88010a9508c613b800483172b840368051010e02dc56d803915be362c3d9818b15be130c23183b500da362c3d9809d060a0bdc18d838305e60d0c0288a9b016e2b6c3e2870501921a944ba89e10926372428e847d16f2288c50b8691102612cc476800305ca017c6f282c704620c6c3ae83e10cce107c07384a10e5908c616585eb08be1d6c3aa894883172b94067869f143a20445788a4302c9021e57082f115ca204450e8a97010e10bc1818c8e810f02dc56d803915c20d0c1788ae5118a32540c5806d00a22b640de8e7d0d1a19ec71585bb1b1a2a1419d88371cce31941e38a790b2e033c23181e11a723be41da8d6315a23a9c12c8ee9109a021c53c870f09f616644a68853088207a4322408798fe2114415890113962ffc650881904ee04fc64788fd010e02f470a8a8b1a363a1c5f48a770c9a061c78685431766000c14c41bd80da2b9450e8811152e118c1e383b50646219411884c3037a04d418183f285e312dc56c42b995b61c3c30942599022287453c83c70b2e124c3fc82f70cf908c65728811016e2b6c50e850500da0d0c6c582f70f662a5c38f887504620e620decd8b05ee0e620c5cad900da2b841a18adf0646362c18d886505ee24843d982e7079e130c44480c909e22b9450e88110f2a11541818463193901b60368ae081ab) (ReplayFast.packedGroup 6 0x316c402808115ba280c2498ae7009e00fc054879902ee34240318269016e025c205804703b60f140b88133186a08240a882491815011e1c182f7060e0f3428e400f95ce00346848ad904c2016c432400d95ce00340ed81dd10c900365738177059600d401f80a90f32003426c8adf09ba34a469386fd0e06020456e8d490f1a1e8455a8abb0d6e003c01f81771a922ad455d8d291a4e073c0e480a91686019c17686af18722b5c5018a4f15c22a340ca400f95b20fcc114821d16561b1c34c889b113a0bdc491400d85d200345738269016e05dc5748961076e1ae45078d32801b2b9c0408add001e2b7c3fd811502b20194042803f01521e640bb8adf149e09a405b8d2710ca0c1c18281dd00ba00342d3820104061e3455a8abb031e048c0238497147a22ac3398079041e1d32007c1150152020456e80b71a4e01a41e7838315ce05dc0078177079e01a405b81d1118e080c10786a910c9003e56c800f1302260c4618865031a0b94220800c801f00fc1e780b50f1a003c054879902ee0e0c0348065016e349c1f98a5d1156230c4328307060a256c0c781dd0f86169c07a80d2816b05dc05a8864822b0ba40e28a7319762b7c1e7838300aa25ec4328ae6801f00fc0078abe81770c5c023890f0d5d003e5738177016a003c1828ae6801f2194573800f029502d6008800c81030bcc57340458d4e07fc26e81d914bd00fe573806501020bfc0bb8a03149e00fc0228ad7016a156c5a787970e461c944e3880115c22b5c4b58424808b026c681825515b100fe08e8115017602040bb82670152097c14782ff0702013c0408177016e280c5278dff15c2046c527803f14062b84227813f04ce0fcc0e683a7008a342208dcad91a062b1456b88c50ab62b9408d8148823b1d9c56e4067816e099c14680668237137467e41158176020417f8177007e280c52787b914e6101c52d8ad91306340c56b80b5169e060c0bb840715b2340c56b855b15c225ac10c82f7096502ee01f888f15c1020601f837103be074456c83f3033e0eec0ee81db03b2297c09f84630aca02442974067827e10241194047862e22ca01fcae1007e019c0e88ad90d3e01941f981d9008e2b7c034808112f229841c18055143a1fc4565408195be013c573406795be02dc0dd4055986e02ec1a3404780ca2b7c01f8ae115ce013c18f80550786011a02ac1df0235013e03480b704ce172c26c83af1072159201fcae115be01a405b826700aa2b9c56f803f15ca013c61a831d10c9015665983af03ba061c573404f809e2b9c0bb806502362b6458b8b4e808f0c74432403f95be01a405b8ae504ce07246948d27039e00fc0ef84c915ce09f420b838d008d00fe08a804f15be02dc1338d291a4e073c08d81990bb200fc5738115009e2c5c08d8177169d00fe02a8067046e2a9c26b818f031200fc08e4055809e045408d80b704ce2b7c0cc85d91a52349c0e7852315ce01540404047865e0d2c05d8047038904760348267023a0e345fc411d84ce34a469381cf05061e2a01fcae5023a00fc141822c80ab09f40bb806904ce02a45a78c39118e015456b828f050619244b185a9024a14aa0ccc04f022a046c56c8b1715ce05dc5a7411b83b207440cc87b8822b2b7c03480b704ce32cc1d781dd030e2b9a027cadf00d202dc133831f196604fc6fa84d903b207fc56c83f317a6013c684408195be09f40bb8069016e099c50180a907060bdc18382f3060a256c2d383ef141e1ecc08d8055022a182404080eb15ae145c1b686470349045656f84d1040a04541a541d381760cba0e6cae10b560fcc0f841bd9bc21c420cfc1d903a217dc0ccc40715b106564478a7a82eb29642098ce682972b6c0bb83208027269c63683cb0cc1003600680130b8d02d614787cb04a501360268ae680f734546828d9f150a3534180857703f90196573804d816e077c13480a9037a013456f831b09920e0c334806904da0db405e80491645013603280b515ae01ec2ad804d064a0ca41938ae1030a25ac40e814b009a0c941938185103a2b8405a87a510ca074c064414b95ca287454b881109460974473414995ae25ac113897709cd01361da84c5016a2b5c03d855b00ca052c0ef8a2d078e13c40ba8aaf15c229ec56c85b312de27c43498605066201340a4417595ca24f40ef8175016a14cc56b4175898a02d456b855b15c2159c0ba4149853e1bc203dc2d715b202d456b8ae112d616cc0e680650296223c54d89b90ada1e5c38c8717185e0d5a032cae1016a01940e682d715b22b5c03d896b0ced019605a8ad70a9e01945a3881d15c225ac3b0874700a101963a38dc502ee08ac05a8ad70a9e051c0a581df00ca065438081b9033206040cf851715ba17c402a81f715be2b1c57283c105ee0522032cdc502ee08ac05a8ad70a9e051c0a9814b01521bc424486eb02a22b943b381e307822b74432806505ee124c19382d900f225fc0c98055131e2b7a0a4c14911d108ae05a8ad712d62b820a5c0a9016a052c56b41bd816e10d40de80a9016a02dc599831b15ae052c43282d90ab615d428341bd95c202d456b8dc50bae0fe456e896b0a2e182c34b414b851e1f2c254412384761a2c56c40ed929a08aa05acae71b8a077c262817515c22b9c05a80b703be09a421a813f087102d60a58ad90e36052c56c8123016e))) (q (q (ReplayFast.packedGroup 6 0x2b6438781d9111e2a5c2ad8811035622bc13b813f191a03246528032810f1f743f28405087a0f4c3d58ef9103214841864075816e0774699406589b22d2201ec03d15cd016673e868d1a2d014604c8444809b2b5c56c88b715c100f6028803d15ca048a01ec04d15be016456b803d0fd22b62026c2ff00ea016456b803d15b201343e3871b080e019457085b312d60d5c5e78557149a1df4216407580a200e403480df0992016456b803d15b201343e3871b0156030c2f98ae5060a24441e0847b07060c6c25a834b010e0de457084e5044a039405081130742091416d81fb081201d206fc05915ae00f456c804d0f8e1c6c20383c715c216cc2ce8a7b03e225ac0d48193116a22e41798b7c809b013456d405985fe0162043c1d306950166028803900b224440dd405995c200f456c840715be0f1c092811915be0f1c01e8ad9024a2b940e082f3076a34bc04e8ae100a21ecc183816f00b2014401c8277007a2b64247840b01bd01661ce82f7060a244402c8ae515ba1fec4bc842908c6138202cc08700b20f8a08cc40b15c22b944088c8f143a0bdc08c413796ea31fc067844080b300e426285f5026e0162092c051024700e40be815510c90146028874700da055413b80df10c904562928c2c81bf13141da83b102e6046a064cdcd09f9014602882f315b9014617f830500a22874572806d02aa23b4348405180ca2b6c0648adf05fe00f456c80df05ee2a841e387c50e36101c5708d2f00a2041c2ac8553089a09dc56f809d14e6113c68687a704ca2672083c0ed1995037e0328adb007a037c56c40ed95b21a4c31f40c980ca2b6c0768a4b005600f417f810701922b82083c2ff063600f456c871b013a362c570806d015e2ccc13b84c900d2244443287c31b3a0b94073814111fe0964674844081db00ac03282ff063600f456c8adb0e3609dc034891115c201b405780c9166602746c588650e5a039c1728a0d04b102f60878d9680c32fa43468ae0807b00f405e8ae0807b041c56b803d01da2b94182806110ca24ac5708a971022010c03c878e820f018408380bd15c1041e6bf8864817b04540768ae512f2078c0a888ac80c30c1c0768ae5022a25e42478ae103c60544456403d860e045403082ff01da2b940328adb083602f456f831b00da00f205ecad7058a02f435e8106817b019456d80ed15ca04540618ae115ae1f2c5728a1d12f22a5c3ba816c80c32b7c18d8039017a13240eb8a2507c217041f4892b05aa16dc10b8060823b1c94237411b84ee258208ac115098a075c1da827708c6021c09f8c8d1a6615e4470411585fe01b2082cadb0e361f1421640ed81da075c27483c1145903b61838c35091d033606686a681bf2b5c570860508a5034e5588ae0816b1254531402b80562b6c0bb8b4f03b607744324045827e09dc13d8235008902c611b80630089021655f88d701be019e4438592807700ec699405b827e2bea023c71b080e158201ec09d04ee2b7c01e8383056100ae01582ff15c222841b3837305a6146c572846705e62b741bb82f704ee020456c8407055a1c6c56c840707662b8445081f10f8a002455f874d144212b412182cd0d322c7c0f38a1909260b8449a893f0722285c5bc86d30d922bd415387ae80570bfc1798add00f200ac50e804703f22b846e98835016a286434a84ca808f00ac02d8ad706de0ddc1798add05fe2b845d2855d0c6a01e4082810b0212204441a8a1d05ee2afc54b876505d60b7c03388a1060a0dcc18385e71afe011c4328c2b1719019e56c850d054a0d32015cae100560b944328ae50b6230d456c402b95ca01e405a8ae500b62b5c1b9802b0f8a020456c402b95ca00ac55f82f315ba2b9457088ff00b61af435d8bcd15ae06cc058402b80b62b5c1b9808504ee2b8455f805b15ae0bcc56e837706ce2e0c0158079157e016c56b837706e6019416c842d170e1bfc43282e701622c7a015cddb18b200ac1dd82f5074e019c513810b14ad02d60ec837706e619cc4328c3515b21c6a058c37706ce0dcc13b82f5073e02141798add05ee2b844058b8300ce0efa042cad9010335fc6a74067874e33f202dc2ff05e62b741b983070be61f2c2ad805b15be019c04088c515c102065728abf05760b3c48a85c50d220fc457040678b5e2b8202dc2f315ba294a01ecadf070600f2023c463118209dc204801b003e271c0238ae5075a30d4321842709be33f456f82c701620adc26e84cf126e322c5298b010fc624ac56b8dc700b60d946bf8ae105aa00ac5f6405b9182271c0238ae508c6190c56f801b003e137c16383ad1916294c56b8409084e02c43f18c35056e24ac49b829900562b82023c05b060e011a02dc9c71182015c55f83190e46136456f888703d62b8202bc463027e2b24513404791820eec1da86b903aa2afc5708a971142058c5b6403f89a606f2007c88f15c10036570800d18b6020456e800f15be1fd468480630152280c5278269016e223c227803f03b604cc100820909ba01240768568807f293c0078adf1406113c447800d18b6020456e87f515ce342403180a9016e00fc527800f15be280c227888f001a316c0408add0fea2b9c0bb8d0900c602dc1c3856909ba2e7457481dd176a0b5201fc13f154e230c4328ad909ba0fcc4d288050ada015c56b400f95ce2b8417f800f001a) (ReplayFast.packedGroup 6 0x2194173813505ba13e427780bf09d625b45c48dc707fa0ffc1fd807915b2040429d8397050e2baa038cc65119a082a013c343016e00040038adb15ce078c27d838305ca0c7416e82d30a3a201413c821e800f0d0c2a9887d0116054c5738463068608b405b8adb03c60ce457283ad0b6a03cc00081eb1286242473e8ee91d4e363433d8e2b02e60bcc4328e150a2a20dc052822d016e2b6c57381e3070602740bc817308d60de41cd855306860bdc50082d3098e219402f82e505e60ce457283ad0006118c1408027156a2aec27d813f028e1d242758de9058e0d4c2e4800707da01c4258833d012902967348c65109a04f45ff89cb119a34e413c84c081172dfc17b8a0a80532b9c1d688a7025e118c05b8adb06862a5c24a888708862684635830704362192000c8a7016e2b6c57381e308c60d0c27d84d9027e022c57380b715b61ed40f1805100d20e0c04e827704f613644058343104a000423183ad0a322d8c2a38cfd144e0b1c06e82e9085600d401484930a3a1ccc36082d30c0e0c742358323186a19f45058ad905c21f140c487710da2234c25f408b95ca0c54221827906920fb2028c463016e2b6c17584810d4a190c61a8050804f0d0c05b8adb09f62b9c116806d0e1e05ec0cc80ab0bba181c570829b08c608d411c85b5014a009c5c386f3141223fc17b880b04ee136409f8a2716c6046c16581a3017e0ba4184808b092630d46d3408b860e11dc56b848505022b841c1834310ca11ac26382d30846071c3f6808b056a0b7a0c6c6750329009e0368ae7068602dc56d84fb0e1e05ec2ee819915ae2b8414d8463046a08e405285b50f8a2b6401382e700a30e0c03482770b9609e469e8050804f0d0c33d8e2b016e363401c806d0332325454285bb15b61f1419d88371a2a078469c87bf0f9a2b9c27d870f02f617741168ae10536118c11d8235047202942da8ee91cfa3a9c16e84f910020004405818d016e2b6c5ca870f02f6118c05583830f660b4c18e88ed004d063628e887710f621e465e81cb031a21246828c83034a08ac243884d151604f433a819517fd08ee05b8adb0e1e0a6c11e81fd09f108e61c1806d15ca033c0fd823c846b0eec1d68ae5019e2c0a119c09d0706131c4328275193908b60158ae6845720f43bf868d0e6d08a60158ea68417272c1054027816e2b6c38787b503320f6c36d8ad9051e208c16f802d004e1dda105c84d17fe04f20fec811152e287405b8adb019e261c1bf869b075a0a8a0fdc343115613e41698874834f02dc56d803915ae370c162855b0686139c40686de827b3ba45728efb0a4207ea024c4d900d20eb41c18277014e036409f85cb08c6015c6118a87027a277402482e30416179c56c419f9cd239f429b41398272067c0d38d1503fa04e40cf81a71a2a34140d241fd83fa363456f82cf0d9a184468281bb1b3e32542ed8ae083fb31fc682865c834f3634573816f15be00e426c8ae515ce2c2409f846304ee35840d38995053a31b20e6cb7101b106ee56c8d63093d067e56f8069033e27e456f8ae515ce07740dd41a58cba1dbc6cf413995c239f40d28ee902723854573846115be0b040d28b6315c904e67158c83045635844ca8217163238ac641822b1ac22b644ca8277027236342328d2d18d906960d282291b1a003433781cd03f908a65728ae715be11946ff8dfd04522b7c26c8b091ac108a64ca8c6d16322d620fecad91ac608a20e6cadf09b201a45738b1711560d741f481cc834b0d0c05b870f14ea02bc6c68b8f08ca260c0d28c7f048207f46368c95132a147c4648d6282732b7c0348ae515ce10dc09c802d16b108ae5728ae715be08ac0e881ba84572b942908efb1cd236342328dff1bfa26a4632884d10a226a457285211df639a41a1867b1a7e272c5ff8ca11146030a114c00d1a4615dc6b942279a9a336411a87d0833f09a40cf42258f8a15f210bcc6d1ae636340068d22841f2b8447a8a9103e1082613b81331791035e11b81fe80cb136454380d716e20192103cd0506a108160bb84fc84071a3457041e9909a07a20fdc85103f5080602b82de83d321440f441fb924e079a0f4c93303cd063e1a181e9031d07e6447896b0b0907de3288ade823b22a42ee811c828f054c0a385d483d702dc15c406d95ce01b2061c0c3007a1c320f3c0c3007a1d0a0f1c3430525077e17e834282eb101c0ba415782ae0d0a0ebc3430eb907561968342819303245734139816e04e20e9c0b70935073e29c8342839b02dc46140098f92002202accbb00a905a60e881688393114408c41bd86861ca20ddc0b7040d06e648c8342836702dc1c441a5816e1422023cad9008d067e05b83ae833302dc49c41958ea62b82062c0b70189063e3418342831b0d0c1f24189816e36aa0c3c5970685060e05b84d482fb0d0c567417b816e31c20b8c0b717dd02b60ee80ac8173077405c405380a612420b6c26b0921058e05b8ac482ab02dc11c414b872622f2069c557111e20444b580d30aae25ac40888af15ba287427340d38f961af450e8489062621ac0dc80d28293118c2a380d882831ac445d81f0824b2724199412381562b8404e896e823334540bd83548187030c1f340e595b606145a740df95b605dc6a440c38e1600f2050cd1b00b10266392889d1105016602c8ae080672b743e58ae70e36)) (q (ReplayFast.packedGroup 6 0x19ec05b8d8d1c2a280c02889090a2a2b7c346805f1a7208a42438e7d06e902064a286a280df39f44e5405f80723454501805112861a140f080fd192a2912013c15b02a602dc56d870f080e1f142d8860c800f002c0038ae105ee02dc56d870f00022b7c37189c30ec629e40138c13156a2aec02f82e5186a219202fc0b715b61c3c0008adf0dc62a5c1a188870072287447f849518a2156442d8a01175a21e41ec87a2800f0004005805f016e2b6c56f8a79004e0d0c387806f0002002c05b8adb15be304c0038ae080df1d442c78ae10dc6261c24a880110b5001e05b8adb156a2aec50e870f0dc6113c37d89d10aa6001a02fcadf14f20d0c249818715c1014601c8d15101234141a8402793aa273c195400b80022b7c53c80b715b61c3c1148d8d007234541a18ae51df2221c0138c1315762ad40058dcd05e623fc3cd8d051c2a0b942c7898b06a22cac11080bb101224241d585151a72118c17b88650266068402880011cce2b7c1a1867b15c21a34024405180a2156c31b8cdd11b5014601c8d151a0a0d4405b8adb15be304c55d8ab5068629e42c78b2b017620246c68c951b3e121c2d88ae0809339f41ba400b816e2b6c572800115be1c3c02480b715b62b940008adf004e304c55a8abb0686221c01c8a1d130e01445728987016e2b6c0008adf004e304c55a8abb0072287453c870f068620042c78b2b15c2204447888f500162b9405b8adb00721a54628859b0a51002e0dc818f0df6154c005898a80a301442ad87cb185a2ff406289cd163a2d44569862f0c6e1742028cae5130e000456f80270686221c50e8ef914f208a45708811030e19f43a0805100722b9450e80b715b61f1434f8af105f20d8c15081b880a30bcc05b8d8d0072325454281e11a72000456f868d121225e477483431cce19ec7158e150a2a20dc4668197109a21440f388a319422ffc73e89ca80931b8c5704029908a20ac1ba402780020dc456f400b8f121222003c0b715b600e437487870dd90006573800708c608b41c1834300162b840248a1d10222a5c0fe81fb000205e40b9846b18fa0bdc1698865073221d4172869505ba00a4265400180162b9c0038463000208b45da805100be0eb422c830708e6009a02fc05115ce08b41c1800b15c20124003846303fa07ec54b8811143a0d0c17b830710ca11ac1728c7d05a60e6443a8695099501460058001002e2b9c00383b909b2046a024c001045a002c00b809d15ce001c231838315ca0eb40248ae7000e2b941d6800b013a00041c1817310ca017c26c814880932ed422c830708e611dc0138011170a08cc0c880d8804f0eb404e8281070611ac16a8c7d00be199c13184cd0291002e56b800700022b9c2e5808b00162b9c00380010b962b5c0b9892b012a2b940248ae08017002c174827f012a2b92005c22d15ce001c00082f7027e09dc01c80b715b61f2c2ad846305020e0c5bf81a30016028c18e8667012a15d41bc808d15ca23a407583ad017e225c504400b95ce118c09f8277034600e45bf80b715b61f2c2ad8865001611b437c8ae50dd230d44d5400b96fe0bdc1a1812d15c1001e68280391a2a000463f88e500162dd411683831d4e02dc56d806d0e1e36341a1867b1c56014470a8515106e0204051831d0cce0de40038ad1002e009c13c80ef15c239f477d8ad91ac2059c64a84070d420f7c69c873f18da320c0374007845a0e0c04080a3063a0de43d982f704ee01a40008de10cce02dc56d8ad70ab61f2c00385ed014a156c17b80b715b60d0c32a865b01a20d0c0578ae081a330b434084b315c1029631d80790f1e2b6438986050dbd001e05b8adb15ae1f2c2ad82e50e1e086428b80e90cb61e3c56c84070e26254c2aa81d5000e0b82040c081068619ec71580b71b1a00e468a800118fe002c0288e150a2a20dc4728b7515ce08b47538adb00da1c3c17b8865186a2b646b08167080e1a8469c8c83014a3bec06880b715b62b643e2827700d200042ad80dd04b22b843028111022a1d7a06ecad9016e2b6c1a18ae1015e04544b740d195ae3254568801707be2b8473e8c6d0e7e01be1158a8b1a1219d40ca806f17fe219c743853502be251a052c0b715b600e456c87c500da101c3878a1d004e2c34287869f034e169456b875b0eaa18cc374897112ba2ad46cc81de81030204572409586862314570408b814e09dc0348383005a0342040c343004e2b5c4628ae080a30bcc5734027845a01b405b8adb013a2b841a18383143a231448186d915ae22ac2ac8b5706f10006036800106862b8405b8adb03ae2b6427d86d915ca2b9c013831d186a2192013c06d00020d0c57080af016e2b6c38781d315ae075c56c84fb0db22b945738080800f200c28e400195c22b9c05b8adb068613ec0f18001000e01440b982f710ca0b9416e802710ee09e410f4051800202dc56d8ae708c60d0c27d805103fa0b74172834905ee02dc56d834309f60004573846300a207f416e811d05ca13bc4088a9716fe001c3da870f08b2219409a84eb0802193c2408a3f0da21b7431e405196fe001c05b8adb15ce078c231834315ca0eb422c82f7011621dc02882e7043e09e44324051816e2b6c1a1800115ce078c27d82dd023a0144249408b95ce2b941d680b715b61c3c00081d303c602742318281068613ec505855d004e) (ReplayFast.packedGroup 6 0x34545ba8809150a17bc63f40f395ba1fec43e8951070e00fa077ca970dc61044041407190122dd405d807081d7017457383b9076e159203bcef900ed021656b809d07762b9c183889f176a06dc0ce8bba80ef3a9c3eb8841109a21440f388a319422ffc73e89ca800303ac56b809d152e223c20883bb0d6a133c5738409102203e400087b3022e098c1cb87ed198e2c52000ca97111e10441dd86b501f2136473384cf16620214753867b0d1a2b9c000855d061606bc66e8a97111e10441dd86b508fa136426e881105ee19f42278a3f044207c2000cc9515ae1ad4204810101fe04340878dc7028a2c6c03b816b1df211fc4638e7d1a2a2a140008639176a36344678d4d060e2194359894f0bce1cc469c822303760dd2075c82f15cd03a606e87bd027e2b9c13b80810235037606e8bb515ce0ee41e8808300ba159206ec7bd15ce118c09f80dd176a1ef409f8afb15ce118c4088a1d111e2a5c26e8411077632bc35a840106060bdc2cf8773060e19f456b85e7089e02741cc8b2b00d6178c2a6822103e1037604183ed00ba0c1c35c4091911e2a5c16887bd010601745738463027e0fb413b808100ae238404888ec81af223c54b82d10f7a2b9c6e688ff15d20b2c172850d01321ae4583813f09ba020408d40d180c6020a062c13f069d02fe443888f152e1dcc4088a1d10b6282c03385110aba026467980790281029652f80990e461dec49188470e4d01ce77487ab103201cc0f340a395b2101c38d859d03f1028656c87c7022502563468d7a811b19ac0cb408b95c239f41154083827e09dc5a28b9c8103018c06b4071934a31fa037c08307b901b629b8c57032d017e68a852707d6327a028c22515b1012673380a080530abc07d8c7e804f2b7c0278ae6801705bc08d400595ce00060008adf016e2b6c1a1800515ae294c17b800b000a2b5c01c80b715c2000456f8343118a1a3473e8ea719262a144848e671b1a02bc3028ee903c234e443182f300e1002e03680051d4e0bcc05b8d8d0072324c542800115be2b5c2ad834315c2280456d87cb0e1e25ac3b0818314f2223c0c388e91446002c570888f15ae25ac62582e30b6603f4107813a8017078469c8cff036631fc4628efb0d1a39f44848e670cf6385428a82c306e90016036800115be00144478ae0800b0bcc0028ae0800f2ffc0244005800e002c0008adf14f22b4405b8adb0686061c0138493000a009c1a1800115be29e40c380b715b6027434680071df638541148ad11cce363433d80391a2a04a441484fb0ab207ac63f89091286145401483430cf602dc6c68e1500723454484851512862b6c27d8c7f0ab21af4414800104522b447338a4f12ae17b464a8d010d0a34e468281bf1cfa0dd2014c44f039e12cc3a8838b12d601ac64a8d0101b2042468486851a7239f41ba8d05037d001600282e5025e06e467f81eb0aa600a40008adf14f2061c1838039016e363470a8d15121214544a18c9500022b7c52783430d1a3bec1148e670cf60bdc1828323165a31fc6808d050d0a06fc69c8e7d06e900a617b8a0a800b00040028d05011900161a18005104a07ac4a1802700022b7c05b809d14f2061c6c680291a721a146fe8a4f046207da014c3430cf638ac05b8d8d1c2a001441281eb1212145441b802700022b7c56d868d000e1c3c1148e67119a065c0148c5d10be3ba4426813d17fe39f44e540298002399c1a1867b016e363470a882503d6242428a8adf0d1a29e40c38efb080e2a4c5468029090e39f41ba40498a6a04f2014cadf0686092c4a581f6800b009c0008adf0d1a0d0c05b80071df6385453c822915a2399c6c6867b007201245bc8005080e358c2e6851500be25ac4688c951cfa1d442dd8a850b32241463f8d39005100160248b79004e0d0c0008adf14f2061c34680b715b6001c70a870f0452399c6c6867b1c56317442f8ee900a20d0c0008adf016e2b6c013870f007229e452f8ab5144602740038e151cce363433d8d151c5625ac4ac8c95150a233c03788cd1a7209dc00286851a0a0232037c0b71b1a00e464a8a851212145441b8adb0e1e2b7c62e885f1dd21a341148e67032e213409e8bff1cfa272a028c4b3149e014448489430a2a20dc0378d05011901be3428d39119a065c426813d17fe39f44e5405f868619ec05b8d8d1c2a101c2e6851500022b7c53c81870d1a3bec73384b3149e014473e81e11a720dd42438d05011900160c383431bfa293c002897c8093009c1a1800115be29e40c38493016e2b6c04e868d000e3bec70a870f0452399c6c6867b007234547158157141632542a98a85119e113c0e781bd12121d441c58c7f0a2a01ac680883701b2042468486851a7223340cb804918ba217c774884d027a2ffc73e89ca809302dc6c68e15121214540008adf0d1a399c1a1867b080e121c024402780022b7c05b8adb0e1e29e4013822f000e3bec0458d050119009e0008e67016e363402f8d39119a2b6c0038efb1c2a2aec55a809505ee000473383430cf638ac05b8d8d0072280c02889090a2a20dc56f868d032e2b6c0ad815314f2061c11484070f8a268c349802700de2ffc29a813d0a021af42ac836314020a8437a812b01021e8a04ac08b1a0a023605b8adb0e1e2b7c01c8d150686367c32e8c9518fe33fc0be87ef0365022e0008e670686)))) (q (q (q (ReplayFast.packedGroup 6 0xbc03181cc805f3ba40d38ea71c56196456e867b1c2a2a2c033884d0cea33f42238ef910a2079c4518ca1012a2ffa00dc20913da159200ccee915b6069c7538d8d1a0a0d4463f82af0d12059c69c8d610296103c32e813900aa208470a866b00da213456e8ad9080e38ac33d8a8b1a361b845ff800700e628743f2806105663a1c73f88110032223c0d581030aa2028a00cc5271506017a00bc307027e118c13b8adf00d2136404481ff0d72115c03f804a80072b9c09c8adb15b21c6c203802f15be39a41c180a700062b6c0d3802f15be0e0c7348d8d1a0a0d4463f82af0d12059c69c8d610296103c32e813900aa20845738d4d132a09dc7538ad900ca2b5c64a8ad1013a31cc1c7801705fe2b8473e8add1c2a0e9471589010286044433d8019021a006c7438bff19b20714210840d06d610c422e88a30185000e0018463027e13645728031027e2b6456d871b033100c604682770e360dec0188dcd17bd0236046812315b1023604483bb0d722d9c025406595b22b6c3e3871b080e060c455802f15be01a40d3838304ee2b8445488a7091616cc032877d049a17b4046809d06ad02361bc87b30f75019656c840715b61c6c0c188a70f8e0454216402f95b62b6438d802f14e605ac570402f95b2101c56d871b027a0eec573813904ee118c09f806517be0224733800315ca26144c3881b15ae00bc09c8d4d18fe341432e8d6115b2101c56d871b027a069c57383bb00ca2f7c0448e6700062b944c3898510362b5c5688c9510ae3ba46c68351055e1a240b38d390296103c02a882104ee3a9c00f8b1117d609cc70a88730cd60234370884d17fe0164039402f805e0dec63b810b06c20fd2017cad9080e2b6c38d813d02722b9c1dd806517be0224733800315ca261c4c2881b1df200bc1d38ae0805f04e46a68c7f1a0a19746b08ad715a2325442b81a715ce02247338ee91b1a0d44157868902ce34e40a5840f00aa208475381af00ae00bc66c8273038a385444588730cc60ea433586e1025205745ff884d0225022609f846304ee0e0c03484d909d60dec06c808900ae2dc416f4065827204fc573846315b2101c56d871b027a0eec13b8dcd0d6a03dc0328e6701fa046c00b87e715ae0284570406582722b9c0018ae504ee373456d8ad9080e1c6c09e83bb027e01944478ae080cb138c08d87e70c8101566a68d05055e36341808a8308c9000e09c813f15ce118c13b8d611a0a0d440a58d8d18fe0abc34481671a72103c56d81a71d4e2b6438d85df075a0c0441080030d761af450480c908f22b7470a8e2b1202050c33d8a8b00ce346c37080070802289c27584e316522b7a001cae7075a04e409f846304ee2b6c56c871b17be015456d8ad90e36019456d8ad90bbe041400185e90e36147c0ad81a717be3634682835118fe0abc34481671a7235840a5840f02720c044108ae7075a118c7538653005e3854335806d012a001a032c16b15c1015656f83830b6a01a4032402f870a0352001cadb15b21c6c5ef85df0f8a2b9c1d6813f08c609dc56b802f15ba01540018b4d18e600b41bd85ff00d62b7c1ca8161058e18541b18693089e2b8202acadb1b1a34141a88c7f055e1a240b38d390272177c1808d6100be222c0a5840f104216845738ad90e362f7c56b802f1c2a198c09488730dc22b642038adb0e36069c09c8ae717be05341c18adf027a01542ef81050f8a04fc13b8ea7024a04bc26e8cfd0fce2c3400341618e3614bc0b58ae080ab069c7538054824b2ca40b08125000d053613b82f504fe33f456f84dd0cbe04ba017c277070a00bc06a82f080bf353463f8ad715a2325442b805e82732b9c17f800480ab261c003402195c201640bc807280371c6c2038183111e067c7158e691156069c753801b004201544d4814d139625e45ff8efb081a06245f48e871a362a2c09c41b9870607cc16941b795b204544b741b395b21f1c38d840715c225ac2ce85b3077a0f520d7c13f1785069e0158ae6833b3254542419995b209dc20380690c8213641234101812a001a029c05302ba1f6c21887df0202079a077c01f00360af42b840d3901e222c2d086e080cf19d40944043807a03ba019c03d15c22a5c06980430b5e019c0198c0c800300f400040e9807a03a2048c03d0121035e01e80d6832f00f44194087807a021a09cc03d0271065601e83d2816300f4058414d807a053205ac03d016904c601e8130808b00f40224175807a05d20c8c03d06e9063e01e893a831b00f43c04189807a0f4a0c3c03d128d060e01e87b882fb00f43e7417b807a1faa0bcc03d0f7905b601e860282d700f4117415f807a1cba0adc03d0c61056601e8a9c82af00f444a4153807a104a0a4c03d1751051e01e8c00828b00f455c4141807a2c9a09ec03d0bed04ee01e8a5c826b00f452c412f807a297a096c1d903a219e2071c0e3068904ae56f8e670cd60252024c04915bd045e73e8116825309c40cf40e381c60fda08bc19503da272a089cb6510aa24940f3411198ca14dc4d4866b183a31b202fc11102b2017a088cc7f192a3454293871d1a11043e6a68995042e11946bb8d791bfe293c3b5410d9c562b7470a867b15160632080c45d114503fe2dd809f16ea253a04ac09515c100666a6885703922a2c00c816c81fb0d0473340fb8156374207ccd0506a2) (ReplayFast.packedGroup 6 0x62c05b806904fa2e846de84d102a2116c39084410179009e0018305060e0076034846b05aa256c07a80b88037009c0014015800607740ed886515cd0046008801503b6039200ccae705e62b72007c019001e2b7a00ccae7000601a41c180a9115600641798379060e0c1456e8a0f15c222a4453802f0036007460c80e501ea02b2017c00315c2283c0548ad7036e1ea200ec44100062b64173869910ca011c03c80ac80370db46f680e70d52061200cc8a115c1000e57382ff00062b8200bc6070c3a18f2001cadb15b2005c57382f315ba000c27d86ab060a0bdc13b871b015e002400c81e500362e8c00e82e511521774590886511da186c0998acc803b2b6c56c801715ce0bcc56e801b000613ec057844111fe217c67589ac80372b6456d801715ce0bcc56e800900061aac27d80af003207940bd8adf00d20e0c07d87c505ee09dc38d8407007e006c00b800315b22b6c38d811d115217743908b2104de186c2a2401b888223fc42f82e70d3233ac0dc8047135e147446f813a80332b643e2871b080e1d342d88050802f2b9c17f8ad915ce118c56d87c50e36101c09f80170032156c00d869f143a0b144428563043a03b46e680c503422b7419a801c803700642ad801704ee000c56c8ae708c62b6c57283ad003600642ad8adb0006175c56c8ae70f8a1c6c6e6884b0c221d7c570401b89fa1ad456e847d09f616440d940199a0a0d440028d4d013e006456c8ae7034e3a9c6c68d61192a03c46cf816704ae26542a0810f00360eb4017800315b22b9c00d83ad15b604fc13b8463080e00c456d8ad90f8a101c38d869f043a2c3450e800315ce006c1d68017027e118c6e686f3120e28dc1b189e7156a2aec2ac82e105522b84286834d085615fc2758989111e2b7a018c4fd0d6a2b7420084fb144e32bc27584dd058e2b7c4a6865f0b1a1254208402f805e106456f8e67120201b4080402f9c5619647538add1c2a19ec545867502522b8408b800680372b6c00b800315b22b9c3e2871b080e2b9434f8a1d161a087400d8dcd0de628dc1b189e7156a2aec17082a9143a2b844568581148e0c4200dcadb04ee000c27e8add09f60c545704017827e000c56c8ae708c62b6c2ef816f15ca0d6406080cb034218ac0e181ad036201e400b853a8007000c2b780199a2a2b6456d8ae702de177c231813f115e2b941ac81a115ba18ac0e181ad036201e400b8cf30f662b8443a8314802f287456c869f0f8a156c2b1868e8007000c055809d15c225bc56c4003800600b4573827708c604fc165819b02e600dc06d805d10c9000e57382ff002e0e0c56f8e67070a006400b8ae715b6069c1c18adf14e63634682835118fe0abc34481671a720e1470a865d02720154733866b15ba19ec7158a8b1a361b846b0814b081e20840368ea717fe10341c5846300062aec55a8d4d15b21c6c20382f7060a006c1658b391b9a23b4172802f0f4e051409d803101763bec42f853f1a46063468c8890805f2b6c56c87c5034e3a9c38d8407111e226c73f8e8700c2044c77d8a1d15e2023c34e8a37135a07ba00dca73006a0d7c0ac8ae0802f04e409f8ae708c62b6c6c68d0506a231fc157868902ce34e46b0814b081e197402a882104ee069c7538ad90e36101c00b801b133238ac179865915ba385433d8a8b00ce19d40178ae715b6069c00d82f313320de43d982f7002e04e409f827715b21c6c01d806909b203645b8865f04ee01a45398407028a04ec572899316b203cc17589b4807729cc63f8d050cba04e402a8d8d06a20abc34481671a7238ac32c8ae715b6069c1798add0cf6385454586751ac2052c207882100ce0c140018abb156a3a9c56c871b080e399c68d803b15ce0bcc13b82e500ba378432f8030807723b416580350cbe051409d8ae51df6264c2ef818d131e0acc0f287c5123e017a017cadf1cd20d7403484d91a360f5c15f81ff0dc200bc59d8bff1a4e103411382b30c82057477d818680632b7433d8e2b18fe341432e813900aa38545458e671a3629cc6c68351055e1a240b38d390cb219d46b0814b081e20840338adb034e3a9c56c871b080e051409d8ae51df626044c185df031a23fc1598d0700bd006e00b8adb1b1a34141a88c7f055e1a240b38d391ac2052c207865d027201544108ae7034e3a9c56c88ab0126006c70a8031063a25ec56f8e6715c239f40af868d05fe3bec3b4818e80633634682835118fe0abc34481671a72197409c805515b6069c5738ad90126006c70a814315ba22ac00b813f08c6000c55d8ab51ac2052c20788211d4e1c6c20388ed0aca0b2c0d083b9051600d435a8e2b05ee19ec54580670cea00bc539814501ee04ec5728efb066e264c2ef8e67131e346c0f287c5031a247c02f82b2805f04fc13b8adf00d2136406c81ff01c601f45b88bc4802f2b9c09c8017005e04e45738093003600c457384d91cce0bfc1798018806300c4573813907720a2c0448e67003100c601d8564805f2b7c0538089063a1ae200bcee91b1a34141a88c7f055e1a240b38d391ac2052c207865d027201544108ae7034e3a9c4cc8e2b05e6196456e8e150cf62a2c0338675109a005c01784d91cce346c3708bff00b201ca017c1a702722b9c00b82f3133204fc6c68d0506a231fc157868902ce34e46b0814b081e197402a882104ee)) (q (ReplayFast.packedGroup 6 0x10c01c803b006e2b7433d8e15143a2b9429089130abe3bec447840703e216cc64a8a85129e207c41b83810032363401340538076010c01b800f122638542af894f103e2b7433d8a1d1df634141c080191b3e363473384651a720642028c04b00061f1455d8ab511ee23d447888f90b7e014400185b312d62874572847d111e0544349847518aa07e2028c3630dee1bea018c04b002e004c50b87c515762ad456b82e3006223d41558ac102fd00c656b85b3111e101c0f840178026287457285de8027012c3e280131a5e002457285de8027012c00180131b1a1e8461c896e8027012c01d888f0f8a00c402587c5002e004a018cae500622044004851311ee162400c8a310ea1009e7338d39119a0082009c003006e003c0218c351a2a244c2af868d111e101c17b82f310ca08fc56e8e151cfa34bc53e82790cf614540048c951cce3bec4388012802f00ec021804b006e000c01c800f1a2a157c44787c5173e005c0258003111e1f1455d8ab517fa156c5db86eb0df60a2200bcad7192a2b4443881191872095c4a78c7f1a72009c00b87fd006230d4697800905e6219456e8e1504f219ec6418e67126234fc04581008063012c0678030809f012c001803b075a2b9401e80dc809b16cc5fd404b8006230457340478aee000a021cd4d007700dc00240399c5600de17f8ae680632b941ac8af0805f009c338402d87720edc1dd888f0aca017402180028057129c01040278c3218042854021801e01b404a81e8803b003c010401b801e21cc3318543117e0b2467c87e500a601cc0bc8e7e8033016c001400995ce002417f80048013000c0048adf00d213640414013922e0642004c0190d3e004c56d8d8d004e3ba400d847d00562b8400482ff15cd0026002801d156a00240018adb15ce37341798add04ee118c074813f0002068a004c3330dde1564001800f000a35342af87e9192a2a144a78d3904ae2b843468e7d15ce04fc57d8e67005a34543f48c951a0a367c5428d4d15c20024203807b08ca31fc6938c5b0ffa1bf44c4857f069900b6480819705e6183a015c88f15c1009e0098adb02f22b8200dc0190d3e004c56d8ae7080e2b844478a1d09760bcc56e8887004e004c56d8ae715c2006450e801d156a0024408888f080e0b942d88165041e07c44ac88f3003636e2013caf1024e261c067834d082210ac513401d80062b84573869f143a12ec447871b09c6024200dc4631b9a282457486b8803300644478ae080331fa40098adb00062b5c573871b144a219402e8d7f06d22b8402180848017000c01c80d10015004e00181d115ce00440098dcd169e231c3cf86bb0f3a1af4109801900061c6c0e88269016e2ca40ad85ad0199006656f806909b205c2009c00315ce004416b88848023000c61c8ad6801f069c753400d80ba2a1c0018ae503a209a405b81630d4e17241d6820d0422038420e400395ce39f4183802b001e2b640068ad703820bfc570801b001a2b5c56c85b3001e101c0f8896b003a009c3e98525067e22fc0068ad715b21f4c2038ae112d616cc007801b003a009c27a86050ba6003c0068ad715b22b842d9840712d612bc30287d31b46000c128863b0aa2155c27f83d4800735840068c930b76052c00180b71a9a31fc07f801b1b1e34e42078817005a003456b8ad915c216cc00d800f080e25ac257801d0c0a000c0088d8f1df63a9c3e980b71a9a324c2dd809f1ac2093c0178a491442013412188bf05c2174c0c081930352154463f857316ea03fc12889950d6634e41b68adf1cce1a3400c81911a0a004a017c01b005e076406f402f801e2b642038003025e137403a8003002227e2016c0111df63a9c57080a9001e2b64203836d00322b7c73388cd0d1a319404a8191000e046453981750f3204ea013c69315b1006600180a905de0e1400c401d8006003456b8ad90fa6101c09680de80372b84001800d15ae2b643e9800f080e1c6c245896b0c0a01343d085ed185a093c0ab400d95ce1d9c006401989560b5200ac269040900361838003001a0c1439d400d860e0054001877902ee00ac56e809b001e2b642038ae1001a29cc0a3813b15ca3bec4c085e1004e0c145078c270b4e00bc00e400d95c21a3400180b71a9a34544898e150abe003468283511012059c40f8d61132a026c56c826902ee025c3bc822915ba101c02780190036000c05b804f1cce05dc2a480191dd22b843468e7d1a9a34544898e150abe003468283511012059c40f8d61132a026c56c8269012e1de4114869f125a32546cf840313d6319442682ff1c560e0401683351a32085a016c2291c2a04ac5ff8a8b04522b7433d804900e5006e17f843f05ee34bc1c081070aa6156c68c8c951456367c10b801a804f2b746828ae11302260c0138ad91a5e19ec00180b71a9a34542af800d06a220240b389131c2a207c6b089950d1a39f41148e67032200b468a800f15b219746cf8c7f192a19c42e9860b0bb500b610b89fd092610dc4c9803505ee263a013c003016e353468a855f001a0d4440481671ac2265456c8d390806363c32e87f718fd006e73e8e67025631940034019805a10da00ac019002a006c5708ae715be000c04d826915b200c40d380af0816009c0bb8002804f097c01780268063096c573402f878a0b9c001809b04d2097c14a828515b2) (ReplayFast.packedGroup 6 0x34e432c8257008e1a344478ee909ba104405a87510d7a156403585950dce2d346ef805f13a2111c1878076803f138c0168090803b024469983b707721592005c003005e012c447871b02a6138c1dd8090801300e40078037005e010c44780471cce00440008d150abe006c010894f1dd2363412b8d39094e01b44268811152e20bc5d9801f0016003c025802f1a12002401386e117fe0072013c037008632546c68491097234146cf400b8072003c01780370096010c01d80030aba2b5c04e8d8d1a72129c48980131dd20a3c3e286cb162a34a400580951df22ffc00e860f09220e1407784b9008a031c520401f806e010c0078039005e012c00d8ee9008e399c6c680010abe008412b8011129e34e4253806d109a007c01380370096000c0178b9500262874408888f110e00a4001802f0096221c5ca8013143a2a5c36284bb012204fc29183a706b61e1429e85108053239c37684930d3621bc41488010a2200fc27183bb0121009e56e8e1716c22a2c68d86e117fe007200fc0390086003c01b804b000600bc0008013143a204477480471cce36342af801b0042095c008894f1a72129c036884d111e007c44380d7094a2b4c41488010a2200fc27183bb0121007e0078039005e012c56e8e1716c22a2c68d86e117fe007200dc0430076003c01b8039009600bc000855f002600440238e671b1a1a3477482e9003e042408f8ad719260b8c4b5855b0f962a146b180310a2e095c69c85d7094e31fc036871d109a348424880d317fe021c00382b31022287446280c510d6385c5db89c10035007e0218039001e00bc01b80471cce00446c68001005223e40138d39094e02545ff8ee91cfa1a34489886310fe2134447802b10222a5c2b58037009600bc01d800315ae027454b8063003e004c447801d0c1e0e14022402b806e010c01c802f001e011c73380111b1a000401488f9004e34e425380951cfa1a34489886310fe001a013c0430abe15ec4a78027033900a6001802f008608dc00089130abe00440238e671b1a3ba45df85bf00f22b5c649896b150a12744a78ae51df61484005c037007200bc69c886300550006001803b005e012c2ef88af027e118c0b78ae515ba0684000800b01d6020a00bc02f0076000c68a888f16ea00844048c7f0102280c52784dd07450046021803b0006012c6c68017192a00cc68a80130f9634141a88029005e000c01d80430096005c64a8033002604fc13b8d050f96345400883ad12d6363444784070e3634bc62580b1074e316c010804d023500a60dd802100521f0464681a503b21db2026c465034a2452019c5df0021009e017896b0099008607c804a8023005c64a8ae51022012c01b802f002200ca00bc043000600bc01b803b008e399c6c6888f1dd216ec04f874504ee04fc010804b080e1c6c013804b000600ec017871b080e04fc13b8d8d0d1a223c4b58ad715a2005c017804b1a5e177c57287c50011009e029802f111e009a029cae50bbe014c0098cab19522f841d3812119f9014e0258003007600bc38d8407027e09dc6c6868d111e005a010c031037634e44318a850166004c0298ae51df22a5c058844700420bcc4664053950a177a00bc11900261f1463f80b1002e2e1a013c811004d011e01d8018807f012c54b816c805f00ec56f8018804f000c20389f5029e0022009c03b00222b7c00c4011807600640238037001e012c0218b9f00222b840a38efb05e62b74057803f12d61a344478e7d0cf6004c6b1874b1c2a014404f857b103e1f2c2ad8e67004e014c0c88761005e012c001803700220bcc56e8ae1015e00fc2ad896b00a61d843e587a105ae05dc5bf82f7082900be6c6802f037631fc5ba4053808e012c01b800f0086000c7338b9f00222b840a38efb15ca1a344478e7d05e6014456e87fb0cf6385453980131ac61d2c55d8ab51872363428a8031004e06440dd80711a2a177a028cd0506a100c60218030807f012c0238003008600dc00782f315ba19ec70a80110026358c3a58b9f15ae32542dd809f0af6207c61c80271b1a2b8473e868d028e2b9477d8c35007e06ec0288e6703210146001827910c900fe64a8d0501e100c62bd8207013d0046023803b006e010c0098d630e963ba400c8e670062011c01d8039001e00dc0218003009600647338ae10d1a39f477480131ac61d2c1798add1c2a19ec4628887192a00442dd8d8d013e14542bd88371a7223340cb860f03762a142ef8a251b020c1c4de813680632b9477d85210abe15ec013886300421d9c46640279a7236340bb8296802700ec001804b002637343cf8d8d004e000c02580130d7a1aec5948407173e05040988ae505ca30d4432402795d22ed42f38c8d0406005e01d8039001e012c01b8043018a2b7433d8d0506a2027c3a28e150a2a20dc00c8e6708c637343e28ae11cfa34bc0278c65001228240038ae508f6025407c81b480272b8413b804b0076000c00b80fb111e1f142038abb156a0bcc56e802714e605f44c889930ff600fc02580030026287457283ad05e600c400b8d150d1a2aec55a80bb11f201442df8c9501f239f4029403f8f4e2eac00c82f71a5e07c41448569007e1cf41b1894509260bec37b4027809600c40098a1d15ca0eb417980171a2a1a3455d8ab51dd239f401380bb00a232545428052804f))) (q (q (ReplayFast.packedGroup 4 0xdf4006400195ce00e4021800f005e00dc0238e671b1a00042af801b0042095c008894f1a72129c0368007000600dc025802f0026011c4478811152e20bc56b809d001223dc005828f003a1c943918785003e13743a8806b042a16544778c8915ba200401e8a1d10221dcc56b809d00821ecc4478a9709e6001457388870cfa02fc42e80250d2a2b9c3de8a1d03ea0bac44387b30ee62174011887b0d2a221c54b84f3102228743df8b95004e1efc4478a9711ea0f643118a6f0149009e013888f152e29bc4a580a4804f13dc53489f705f614a42ef8bac804709dc09f8023027e2a5c50e8ae709ba0e9c04c872311fe248c416835a8047008c1004025947e113c012888f000a13745378a6909ee009c39187251246210c41f813f15f6330c04140278f7e160c47f8c390859009652f80990e46248c01a883f04ee04fc57d8496800f0254003401f803a0764005828f001220bc54b8811007600bc47b888f1a66007c1dc8864803f00ec56b809d04ee04fc513805700de27d40f887b300490076025802f0006004c54b888f09c604d41dd80908017012c001802f0026223c00f804b000600bc01d801303b200740218039009600ec0178037034e1c946828001002600240058d6304ee23dc4178ad7013a287454b80111b1a157c00d8021129e) (ReplayFast.packedGroup 2 0xe7338c6504ee04fc00180171b1a34e40dd8a8b02562ffc024840d032900160008a73005d0006570800115ce000c00a8adc800700bc01b800300962b9c16b8c3915ae156c4b581d101522d0c146828f02ee05a45bf84630812055413488c5009e040c5728cdb0d6a0bdc405880508b627e443687610c3e)) (q (ReplayFast.packedGroup 1 0xc23d889e8007004c6d782f3000a00bc00080430072003c025867b0abe2b8444781490af6244c0bc8efb0d1a39f470a8051103e20dc001803b0031) (ReplayFast.packedGroup 0 0x2b9c000804b005e2b840bc8ae5075a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8040000008000000090000000000004000020084008000020200020000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8040000008000000090000000000004000020084008000020200020000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8040000008000000090000000000004000020084008000020200020000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 45, 53, 75, 86, 91, 101, 122, 172, 175, 207, 234, 243] 0x8040000008000000090000000000004000020084008000020200020000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

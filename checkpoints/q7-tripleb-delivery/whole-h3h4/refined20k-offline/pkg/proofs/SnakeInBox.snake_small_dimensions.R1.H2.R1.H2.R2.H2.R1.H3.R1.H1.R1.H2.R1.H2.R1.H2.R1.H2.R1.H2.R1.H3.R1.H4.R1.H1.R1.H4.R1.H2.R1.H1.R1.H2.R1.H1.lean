import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x16ced229c)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xbe1642b817) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1b235c4b857)) (.fork (leaf 0x15623c45883) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19a324628c3)) (.fork (leaf 0xf21a433865) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63cc69873)) (.fork (leaf 0x14227c4e821) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f62f45d83b)) (.fork (leaf 0xbe16c2781f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x87)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x14d69328a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1816fb2a8)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x1b617c2e85b) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f636c4d85b)) (.fork (leaf 0x14224446889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b43582d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ca1b434865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1181e9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e635469893)) (.fork (leaf 0xfe1dc33837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 53 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 59 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1776e72a2)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xd618c2582b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1121a1) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xce19431843) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea39462865)) (.fork (leaf 0x1b22e44c889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1a233c48851)) (.fork (leaf 0xf21d42a835) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xe214427811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1566a5290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x2b3)) (leaf 0x1722dc54839)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1aa2644a893) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1a233c6388f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1722a452889) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xee1a433827) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023c4748b1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea35462855)) (.fork (leaf 0x14622c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x164ec2298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 56 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x172ede2a0)) (leaf 0x1e62d459893)) (.fork (leaf 0xee15c23817) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2744888d) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1822844e891) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1021842f85d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ca38c62865)) (.fork (leaf 0x1422644b889) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1d439835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x72064)) (.fork (leaf 0x1da2b45582d) (leaf 0x14785e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1568fc)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b616c2981b) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1c23746689d)) (.fork (leaf 0x16625449883) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3346284d)) (.fork (leaf 0xe21bc35867) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1181f7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da3945686d)) (.fork (leaf 0x1422744a88d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e636c698c3)) (.fork (leaf 0x104a07) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x160eba296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17aeee5da)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x1b21642b849) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b234464889)) (.fork (leaf 0xe21b435865) (leaf 0x12681c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xd619c31823) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1b62744d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc33857) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x19222424809)) (.fork (leaf 0x1de2fc588af) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x10e1b9)) (.fork (leaf 0x10815d) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2744a815) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e2b45588b) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17e2844f81f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15224444809) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1722d41c835)) (.fork (leaf 0x1622bc48831) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 57 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(bitC h 27 1 0 (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x16fed829e)) (leaf 0x1762d4598a3)) (.fork (leaf 0xae14c23817) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee35c63857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19a31461845)) (.fork (leaf 0xe21a433849) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e634c59873)) (.fork (leaf 0x1c22844f891) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x17e2ec5583b)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1d2394718c5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x5b036)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14f69728c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x184f022aa)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1b61742d81b) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a228448889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1b633c6584b)) (.fork (leaf 0xda1942682d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc5b877)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1822fc5b8af)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422744d895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1b635c69853)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15e6b5568)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(inc h 60 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [121, 91, 59] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x179eec2a4)) (leaf 0x1ea2d452895)) (.fork (leaf 0xb215c2a819) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1b235464859)) (.fork (leaf 0x19e27c4788b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b232463889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16629451883) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1822f45d8b5)) (.fork (leaf 0xd619431823) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1c234466891)) (.fork (leaf 0xea1942a835) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x18620c21803)) (.fork (leaf 0x1622bc5582f) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2bb)) (leaf 0x1722d454839)) (.fork (leaf 0xfa1742d855) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16a2744c895) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be3446784f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1d22e454889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x2023045f8a1)) (.fork (leaf 0xce18c23827) (leaf 0x122814))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f63d4798b3)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x18628c41803) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622bc54831) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 57 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1518f2)) (leaf 0x1762dc59833)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2b44e88d) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19e324638c3)) (.fork (leaf 0xde1b43584b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x105145) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844e821) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1021842c821) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1d2394628a5)) (.fork (leaf 0x1722644a889) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1a233c64851)) (.fork (leaf 0xea1cc2a835) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe214427849) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x153ea028e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1578fe)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1a626c49883) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622a453889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x17e2dc5789f)) (.fork (leaf 0xee1bc34867) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2f45089d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235462895)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xee19c1b827)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1626bd296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17def45e6)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1b21842c855) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1f637c6d85b)) (.fork (leaf 0x11518f) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xe61ac31843) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23a472869)) (.fork (leaf 0x1b627c4d893) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xde13c1780f)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2ec5983b)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023846f8a1)) (.fork (leaf 0x16e2644b893) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61d439833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023fc60881)) (.fork (leaf 0x1762b45582b) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1a631c61883)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x123816))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x14227c4e899) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be3646b857)) (.fork (leaf 0x1922a444809) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1942a845)) (.fork (leaf 0x1822c456831) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(prev h 58 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14f8ee)) (leaf 0x16e2d459893)) (.fork (leaf 0xee1642b817) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15626c45883) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1aa334628c3)) (.fork (leaf 0xd219c32829) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f899) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x17e2ec5589b)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x5602c)) (.fork (leaf 0x10d1ab) (leaf 0x14685c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x15587a)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xba16c2581b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a224446889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b633c658c3)) (.fork (leaf 0xe21b42682d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1ca1b432845) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee19c2b837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 37, 13] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x152874)) (leaf 0x1722d452895)) (.fork (leaf 0xb215c2a849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1c23646a859)) (.fork (leaf 0x19e2bc4888f) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x19231c62889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14e29451883) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xe61ac32863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13e2744d88b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1d432835) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1576a7290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x2b7)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc21742d84d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1c237c6789f)) (.fork (leaf 0x1aa2744a893) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de37c688cf)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1722c454889) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x118a2f)) (.fork (leaf 0xee1bc33863) (leaf 0xced96242))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x14624c41803) (leaf 0x130830))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4578a9) (leaf 0x1656c3298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x173ee02a0)) (leaf 0x1762dc59893)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x20238440861))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2b44888d) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1aa33462845)) (.fork (leaf 0xf21a432849) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227448821) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1021842e851) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22644b889) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1c2344678c9)) (.fork (leaf 0xea1cc32835) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x79072)) (.fork (leaf 0x1da2c4568a5) (leaf 0x152e9e28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x188f0a2ac)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a625c49883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16e2bc53827) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17e2ec5783f)) (.fork (leaf 0xee1a433863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3345686d)) (.fork (leaf 0x1ba2844e895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1e634c49853)) (.fork (leaf 0x1021f43683d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x161ebc296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 55 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 105 [121, 73, 41] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1538f6)) (leaf 0x1ee2e45b897)) (.fork (leaf 0x1b21642b819) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f63746d85b)) (.fork (leaf 0x11018f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43582d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xe619c31843) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23a472869)) (.fork (leaf 0x1762744d81b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc39867) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622bc4782f) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1171b9)) (.fork (leaf 0xc217c2d81f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1141df)) (.fork (leaf 0x10e195) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be33c6588f)) (.fork (leaf 0x1021c428831) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762b4558a3) (leaf 0x1458da))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a631461883)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd259d338))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1be3646b8c7)) (.fork (leaf 0x15226444809) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x20230440841)) (.fork (leaf 0x1622b454831) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(bitC h 27 1 5 (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x150870)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2744688b) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21c434867) (leaf 0x124818))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c22844e899) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2ec4d83b)) (.fork (leaf 0xfe17c2781f) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1da39471865)) (.fork (leaf 0x117197) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1c2344678cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x6704e)) (.fork (leaf 0x1da2b45588d) (leaf 0x15069928c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x185703604)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b617c2d84b) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ba36c6689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da334658c5)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15e2a4538a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x390360680ca18822024) (leaf 0x120810))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da394668ad)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e43a839) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7a0d416825)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15eeb656a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x17a6ed5d8)) (leaf 0x17e2e45b8a7)) (.fork (leaf 0xc21642b819) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23646a859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15629c51883) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe61ac33863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b62744d893) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1a233448851)) (.fork (leaf 0x1ea1d432835) (leaf 0x12d82a))) (.fork (.fork (leaf 0x107151) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc5388f) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2bf)) (leaf 0x3703e0600b91682a04c038)) (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1a233c4784f)) (.fork (leaf 0x1de1bc3384f) (leaf 0x129822))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x110a1f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x2023045c8a1)) (.fork (leaf 0xee1bc33827) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x14227c4b81f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x112a23) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1822c457831) (leaf 0x14d8ea)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(prev h 57 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(start h 7 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩,⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x176ee62a2)) (leaf 0x1e62dc59893)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2744680d) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xda1ac2582b) (leaf 0x12589a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x10e1a1) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xd619c32863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1da39452865)) (.fork (leaf 0x1722844c889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1c234467851)) (.fork (leaf 0xf21d432855) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc214427811) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148860)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x18c7112ae)) (leaf 0x1822e45b839)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13a2644a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfe1bc35867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d22a453889) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x17e2dc5783f)) (.fork (leaf 0xde1a433827) (leaf 0x121892))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x114a27)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3646a895)) (.fork (leaf 0x20220438861) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c868)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x154878)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x1b21e42c855) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1b634c6585b)) (.fork (leaf 0x14224447889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x19e3346588b)) (.fork (leaf 0x1da1b435865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x17a2d45689d)) (.fork (leaf 0xea1b434865) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d239454869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1b635469893)) (.fork (leaf 0xee1cc2b837) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2023846c8a1)) (.fork (leaf 0x16e27c4c897) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61dc39833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x85)) (.fork (leaf 0x1762bc5588b) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c632c61883)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1822844f89d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1ee3646b897)) (.fork (leaf 0x13623445883) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xee19c2b847)) (.fork (leaf 0x1622b448831) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14f86e)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xb215c23817) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ae34c63897)) (.fork (leaf 0x19623c45883) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ca324628c3)) (.fork (leaf 0xd219c32849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844f899) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2ec5983b)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1e6394718c3)) (.fork (leaf 0x16e27c4b893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x4e01c)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14d693524)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x181efc2a8)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b61742d853) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16224446889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b63346588b)) (.fork (leaf 0xda1ac2682d) (leaf 0x12789e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ca1d436865) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e635469853)) (.fork (leaf 0xfe1dc2b837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xee15c1b817)) (.fork (leaf 0x1de2bc5582f) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 59 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1776e75cc)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21642b855) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1c23646a899)) (.fork (leaf 0x19e27c4888f) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1131c7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1141a1) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xce19431823) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ca31452865)) (.fork (leaf 0x13e2744d893) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1d432855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11620c05803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x156ea6290)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x2b5)) (leaf 0x1f22e45b899)) (.fork (leaf 0xc21742d855) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16a2744a893) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1a233c6384f)) (.fork (leaf 0x1de1bc35867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1d22a452889) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1161bf)) (.fork (leaf 0xd219c23827) (leaf 0xce595242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1aa3144a855)) (.fork (leaf 0x18622c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc56831) (leaf 0x164ec2582)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 56 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1736df2a0)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1ae15c23817) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2744888d) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c22844e891) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1f62ec5589b)) (.fork (leaf 0x1021842e859) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1722644b889) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1a233c66851)) (.fork (leaf 0xea1cc32855) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x7506a)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1478de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1887092ac)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b616c2581b) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a625449883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21bc3584f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x17a2844e895) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e636c69893)) (.fork (leaf 0x1021f43685d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xba15429815) (leaf 0xea1941a825)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1616bb296)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x153876)) (leaf 0x17e2e45b837)) (.fork (leaf 0x1b21e42c857) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1111d9)) (.fork (leaf 0x10d18f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d234464889)) (.fork (leaf 0xe21b43584d) (leaf 0x12689c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c62ac51883) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1c61ac33863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21dc2b837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xda1341680d)) (.fork (leaf 0x17e2c45782f) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1111b9)) (.fork (leaf 0xc217c2d857) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de37c678cb)) (.fork (leaf 0x108a0f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e2b45582b) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x18e31461883)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f63dc798e3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235c69897)) (.fork (leaf 0x19224444809) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c4568a9) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(bitC h 27 1 2 (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1706d929e)) (leaf 0x1762d459893)) (.fork (leaf 0xee15c29817) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x760d419813) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2744688b) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21a433829) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1822844e899) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1f62fc5d89b)) (.fork (leaf 0x1be17c2b81f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1d2394718a5)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1a233c668c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x5d03a)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14fe9828c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1857032aa)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xbe16c2581b) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a22c448889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba334658c5)) (.fork (leaf 0xfa1b42682d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2b452825) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e635c698c3)) (.fork (leaf 0x106a0b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15eeb6294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a6ed2a4)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1b21642b855) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1a232462889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c629451883) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1822f45d89d)) (.fork (leaf 0x1c61ac32863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1762744d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d432855) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x12222408809)) (.fork (leaf 0x17e2c4578a7) (leaf 0x157ea854e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2bd)) (leaf 0x1722d44c839)) (.fork (leaf 0xfa1742d84d) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2744c895) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de3446784f)) (.fork (leaf 0xde19c2782f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x10ea1b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x2023045c8b1)) (.fork (leaf 0xee1bc33847) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63d479873)) (.fork (leaf 0x1be2844f897) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x10ea1b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822c457891) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 57 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1766e52a2)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1b235c64859)) (.fork (leaf 0x15a2744680d) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ae33c648c7)) (.fork (leaf 0xda1ac3184b) (leaf 0x12581a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b22644a889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d439835) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1546a128e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x18bf102ae)) (leaf 0x1822e45b899)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fa3746689d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722a453889) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xde1a433847) (leaf 0x121812))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1de33c5786f)) (.fork (leaf 0x17a2744a88d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235462855)) (.fork (leaf 0x2022043c871) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc568a9) (leaf 0x1626bd578)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(inc h 56 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e6f52a6)) (leaf 0x17e2dc53837)) (.fork (leaf 0x1b21642a849) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1be36c4d85b)) (.fork (leaf 0x12223c46889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b633c668cb)) (.fork (leaf 0xda1ac3282d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1822f45689d)) (.fork (leaf 0xe61ac31823) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1d239464869)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12e82c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xea1541a815)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15b6af55c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2ec5589b)) (.fork (leaf 0xfe17c2d857) (leaf 0xb4561234))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023846c8d1)) (.fork (leaf 0x1ae2644b893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be33c6384f)) (.fork (leaf 0x1e61dc39863) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x5)) (.fork (leaf 0x1762bc558a3) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a632c61883)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x123896))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x14227c4e891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1b235c63857)) (.fork (leaf 0x11e23445883) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c456891) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 93 [94, 85, 77] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x16f6d729e)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1ae1642b817) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be35c4b857)) (.fork (leaf 0x1962ac45883) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a433865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1e638c59873)) (.fork (leaf 0x1822844f891) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xbe15c2781f) (leaf 0x11b806))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1e639471863)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x5702e)) (.fork (leaf 0x10f1ab) (leaf 0x1468dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1558fa)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b61742d84b) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16228448889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1b43282d) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1e23b4668ad)) (.fork (leaf 0x10d19b) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b635c69893)) (.fork (leaf 0x1ee1dc33857) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xbe16c0f81b)) (.fork (leaf 0x15e29c4782f) (leaf 0x15e6b5294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 12 1 0 (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1528f4)) (leaf 0x1722d452835)) (.fork (leaf 0xf21642b855) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15e27c4788b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1a232463889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15629451883) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619431843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1a233464851)) (.fork (leaf 0xfa1d42a835) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x14620c11803)) (.fork (leaf 0x1622bc558a7) (leaf 0x1576a754c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2b9)) (leaf 0x1f22e45b839)) (.fork (leaf 0xba16c2a84d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac2782f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1d22c454889) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x2023045f8b9)) (.fork (leaf 0xee19c31827) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x18624c41803) (leaf 0x1308b0))) (.fork (.fork (leaf 0xba15422815) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x151872)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2444680d) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ca33462845)) (.fork (leaf 0xf21a432829) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844e821) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1021842e821) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1422644a889) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e2344678c9)) (.fork (leaf 0x1ea1d439865) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc214427849) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2f45682d) (leaf 0x15369f28e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15787e)) (leaf 0x1722dc5a839)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ba3546685d)) (.fork (leaf 0x16626c49883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e4748d9)) (.fork (leaf 0x15229c52889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd219c31847) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1e23bc678af)) (.fork (leaf 0x17a2844e88d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xde19c17827)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x161ebc576)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [72, 102, 6] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17def42a6)) (leaf 0x16e2cc53837)) (.fork (leaf 0xc21642a819) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x11318f) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b435865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe619c31823) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17627c4d893) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ae35469853)) (.fork (leaf 0xee1cc33857) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2c45782f) (leaf 0x15aeae55a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xc217c2b81f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x116a2b)) (.fork (leaf 0x10f195) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de33c6584f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xeadce252))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762b45588b) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c631461883)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19226444809) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xda19426845)) (.fork (leaf 0x1822c456891) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(conC h 10 (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1508f0)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1ae15c29817) (leaf 0xbe16c2b853))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2b44688b) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d21e434867) (leaf 0x124898))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1422744c821) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x10aa13) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13225c4a889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d439835) (leaf 0x12b826))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x6a054)) (.fork (leaf 0x15a2ac4682d) (leaf 0x150e9a28c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x15687c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c23746a89d)) (.fork (leaf 0x12e25449883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x19a32c6288d)) (.fork (leaf 0x10616d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x16e2a4538a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1da3946686d)) (.fork (leaf 0x17a2744d895) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e635c69853)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xda19416825)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14b8e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17aeee2a4)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1b21842c857) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b23544c859)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d232462889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16629c51883) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xd619c31843) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1762744d88b) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21dc39867) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x15222414809)) (.fork (leaf 0x1622bc5382f) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x63e)) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0x10615d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x19e32c6388f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762bc568ab) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x202304588a1)) (.fork (leaf 0xde19c23827) (leaf 0xd159b244))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17e2844f88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x13224444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e22c457891) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 57 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(finish h)⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x176ee65ca)) (leaf 0x1e62dc59833)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b235c4c859)) (.fork (leaf 0x15e2444788b) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x19e31c61847)) (.fork (leaf 0xde1ac2582b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1101a1) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe619c32863) (leaf 0x11d80a))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1ea394628a5)) (.fork (leaf 0x1b22844c889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e234467851)) (.fork (leaf 0xf21d432835) (leaf 0x12c828))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1488e0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x18ff1862e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16a2644a893) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xde1ac3384f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622a452889) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xee1a433847) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ba3544a855)) (.fork (leaf 0x12622c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc56891) (leaf 0x14c8e8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 56 6 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1548f8)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xbe1742d84b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f636c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x19e3346584b)) (.fork (leaf 0xfa1b43584d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xda1a432845) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1e6354698c3)) (.fork (leaf 0xfe1dc33857) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1de2fc578ab) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x17a2ec5583b)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x202384688a1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1e61cc31833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7)) (.fork (leaf 0x1762bc5582b) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21a433865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ee3646b857)) (.fork (leaf 0x15623445883) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xa213c2684b)) (.fork (leaf 0x1e22c456831) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa765c188b305090a0e5668ad505062e4214dc79912ae0494130429994aa29745c783af08b90a565c188b3050a115422c85270a460ebc52e8ad5093a12cc5c786df17221aac14a829792262c94553425584aa2e3a14ac73f02d224e44838954852713dc5fe84f8852304fc0b4428d870e2e3209cc1390e962e42144c939050f24144aa42859706293435986de85071274294427f97221324268807d0a0605ba13ccb87029a15840db424d86a60932134cb89168a2102133c14d09e109965958b0c84c710a4212816e83a7074c5c342619322262c0bb425f8c2a26444ac425d893e163212dc6e3170509662dc858084a3283c1284257879a0f3c0b3425582aa27ac128ca1302ed093e3738b82849b0d340b3424b97e220aa124c581048f0f2c1e4816682ab2e3c4f3815513d509161dd83b702cd090e1c6839302dd08fe82f906e838f071c750423d838e3a7a11dc1c71d3908e60e38e9a846f071c74c4197832e36aa118c1971b5108b60cb8da68457065c6d24229832e368a0cfc19f1b39089e0cf8d98844b067c6cb4223833e3652110c19f1b2506a60d48d78843f06a46bb421d835235d210dc1a91ae508660d48d70842f06ec68b421583763452107c1bb1a2508360dd8d10841706ac67841b383663382104c1b319bd06d60da8cd2838706d466841a39986070c0d18cb483ff070c65841fd96fa19ca0fdcb810c61018e5bf806283f32cac337882a83ef02a40fac48701e907361e2816683972e342af81c9865a0dfa0e3ce9500023a5a0dbc1cf170d06c607a802f01f506b66748ceb011b19c40468b8e835335b40bf8d6e833f363c6c8814f829e2e1a0cecd7b17a235f20cbcd9f030a368206bc6b51715032606b8d428017002c6a98d43032a002c0dc81bb1aa603246838d171a52002c6aa8d311a79065668d8bc91a3903266a18cf9178233ea005c1c7019206ec68c81b91a1606dc67b81b319ce06740cb819f035206b40ca800b20da41ac63b400b801632120cac195192506b60d68c9c835306a4655419f833e32ea0cbc197199506760d88cd8819306ec0dc81ab036606d46968d2f1a36347468b8d071a1233e46798ce119a607240d1819d196632d46578ca3019232820e4ccc301b632f20e3cd311a81070e0e18c9f02f632820e1c19d194506ee68681831a1d06e60d581b719e906ae0dc81bb0356068c0ce8cc5198e32fc6598cb5195e328c0618ca0837706d466a41b98366338a0dbc1b7036a06c466b41b7836633920dacccd0006333a0d9ccdb02fa33720d8c197035633220cbc19f032e32e20cfc1a9033e32a20d4c1ad0352326a0d6c1ad036241ac8348c748363002c64141ad832a32420d5c197034632da0cbc19f032e329a0cfc1a9033e32620d4c1a9035641a48338c728357002c64041a9832a323a0d1c197033a32920cbc19f032e325a0cfc19f0346419c8328c708347002c63f419f832a32320cec197192a06740cf906320c231b20cfc00b18f506760ca8c88832f065c0ce906520c631ba0cec00b18f9065e645819596fe321a005cb7b18f100260048c270015064e0048c25001506360048c230015062e0048c21001506260048c150015001e0048bf5001500160028bb1000d06160028baf000d060e0028bad000d000e0028bab000d00060008ba9000505fe0008ba7000505f60008ba5000505ee0008ba3000505de5c08b7d173905be5bf8b7b173505a65be8b811731059e5bd8b7f172d05960058b790011058e5ba800a82c32dcc005415f96aa002a0aecae10015056e53e800a82b324cc0034157925e001a0aac92d000d054e495800682a323f4001413f91f6000a09ec8f7000504ee47a8002826f23bc005413191d2002a093c769000d04963b2800682471d84003411f8ebe001a08ec75b000d046e3ac800682331d5c00341178e66000a08ac72b0005044e392800282231a84003410f8d3a001a086c699000d042e34b800682071a4c00340f38d1e001a078c655000503b6329800281d7193c00140e98c96001a073c649000d0396323800681c7191400340df8c86001a06cc641000d034e31e800681a318ec00340cf8c06000a066c601000503262fe8002818717ec00140c1800e17e400240bf800e17dc00240bd800e17d400240bb800e17cc00240b9800e17c400240b7800e17bc00240b5800617a400040b38006179c00040b18006178c00040af8006178400040ad8006177c000409b867e001204cc33b0009025e19c8004812b0cd4002409386660012048c3310009023e17d8000810f0bdc000408585e20002040c2ed001101fe0b3800480fb058c002407b82ba001203cc159000901de08f800080eb046c000407382320002038c117000101be08a800080db02f4002406b81760012034c0b70009019e05a800480c302cc0024059815e0012029c0ad0009013e0408000809701f4000404980f60002023c0790009011603b8004807301d4002403780e6001201ac071000900ce0378004806301ac002402f80d20012016c035000100ae0188000805300bc0004027805a0002012c02b0001008e0028029000d00860028027000d007e0028025000d00760028023000d006e0028021000d0066002801f000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x6da16dc149170d09a65918b1d1741096622d8c0108a908562958c030a45082e5088a0d174106ee12c8b9483732e24344826883570ba45c341a985b62e520cfc43b142a2e3a0cec56b06e9065e0bd860881ff26f44dc816881ab03e45df80fe8193109c2118b9e801706741df8197033e06cc6c681a9042a082c00581ab037206ec6b48d571ad6346c69880c91a3a356467586c9170503266788d090192346c6ab80d519f1032668b8d031a2a34ac69e80c91a9d082e1058d251a6234ea10acd31042a34f46a8800b1ad50efe1d48db8833b373c6e683bf1b7606721dfc1b31b12089c118821f875236da0d9c21f077e083c6a881b3042a34fa1dfcd67041e352c6a18d651ab22f2c6ab420f836634c469d41b5834634820d9c1a30416349a0d1c20f077e0f340d981b5077a068a1e6c1ad19dd0efe1d08cfe877b32f402f8cbe800f3a1c0038e88876b3b340028ece875b3b6c1d68edb06ba3b721d6cb8d127e3b721bdcf9309163e421b7c36f17223fec5678ff886df3fe415e8ffa80830104813836f204901065c88041204e0dec812404180822e521d5d04f0326414210bd0570012416210ac20b1a56085c1d081b91a0d082e10a83ab035a082a1d5c3a11a0506b60d68b82875336b45c587791b5d0cbe75d832f1d7109ae1358b88874f2e4424e827e874b2e1c2b083a304c6050c0ee81d687472e1c0f0805103a50e8667c80ab19f50e7e6ab8d590e2a1c3c0bb439d8112020a1cdc943149a18344aa4399949a18644a08954872f0c9c1ab82fc872724344ae434b90a62144130430780020d2c18382fc872319a4415438f9382199432d43899fba14347ef438797222aac62d8aac870b27945c743839ec63d941898a2d171d0df65ca8b0b18ca2c4a0e6c3c1039909d613a8b8886f7165c1bcc36f1721025620a809508350dd619684f086e71de45c5436f9652166c5ca43678df605da1b0c2010406059a1a9c6e517050d26101808280bf017c5c343478a0614140b74343897612e40b3433f934e26b40bb433d971e244c52389bb164a0cce4f38b8e863b2a9c5c8430d84f609ca16fc27d02dd0afe5148a2f02ed056e09b815b17410af629e8b92818f029406380fa855f0c9428182a989f62f5c27a42a194c229b45d0429f8b7a0af214ac7170e322e82146c6650dbd073e3fd87f71741024e3fc87ff174101e65c38b8d05da159c162837f039e024c03c816e83fb2e2c3ba88211139048e5a28279171103be4a081688083409481382bf165a2e3a01fcb8b119a205c450403d91662272015ca1f143605da014c863174100960158029004a2e5419b8b86806f09844ab403587062e32019cdeb1c01009e71d82811c790096014802b053e2e1c23e80370056009414a8035007a00a40198027004a2e0c02080ef02f600ac001803f08fa0a341868b8901fa0a8409180eb187207f44598b8a85430104013802b170611f41508033004a03bc07e82af17150a561768b9283fb02345c480bd05420b440fe8c5305422e2c1778295055107f618e88171036201c158828903fa19d42f587850f010aa617b8b8e82470ccc08c812305520b7c190433391662e2a146cb87004e009401980ef08fa03f40158b83007e00dc0208003051a22cc5c5428d851a0bb45c9428d97060a8415182bb06660bdc1468b8f121a05da19dcb93095a157c18a433993de2e3a16ec49f05b90cde5c984ad066b158418a4333970624ec35489570dc21be4130413f827604fc4aa42b3967e0aca198cb83021e043436e4321970e07645eb81d2863b2e2408c812310910c6e3ba83198e7e1cd218bc31717250c464d18310862f148c60c852685ab2e4c2af82d4862b148c5c9418ba01a062c807429f853e2e4a189cf6308563d92188c6ff15010c365c3814d03aa15845c942ff82ee24344f742fb967e2d0c15242f9961e315458a42f788b2302c22a42f59e6e3d32179cf9d03123e7a171d03705c503be5c9802b170e03bc5ca80290ac212b429142f187861152175c4ad0b010b5e4258b88854f12942c1429b92ae262c153829a852b22cc15d8289121a19ac332816902ee1dd4168428d9706042c33586e1171e1aa417540ef82f6000c0138025005600a40208035006e00cc01f803d177e2e1c14680ef03b22f5c0e9428d81f22e1c5c18b8b05d22ef45c982ed01560a341508b9311660a7c16b428d97162e4c14e845508120a5414642ef97161acc5b488a085db2e342b3838285af2e1c2b081d5029e0aa408682d685d70ebc22a42958ac20a5208dc11b20850b8e08d904085930b245c742df91ae2e2a16ec5930b150b6e2c58beb0b010b665c188b30d4e1b82169c31305a50b5e09182bb02ee243c5c882d5893a148a169c91717210b463ce811f0f35048e09281230f310b2e351865a85930fdc5fc83f8858f05dc130893912022562162cb870ace074a161cfdd0a0e3f7a15fd0250b56409a15ec2050b190aee4aa8c5f12a5046e81e818d207d046608c811b0f310ae6411882102d10aae4e682aa856f227c62a88a4856b263c563895685672d0c5d042b1903a206c0b442a385462e0a157cb8311661a9c36f42ad981e115a14cca4d05310aae4e5816883b307645c342a99712212c6298842854f043c0918176854b26344c78ba085471b7c61e86dc854329745268458853f2b541418c1d0a49)) (q (ReplayFast.packedGroup 6 0x14ae7e08fd084733ec47c4823889b33d9c7bb44d79e823d6226acf411ea5134678c8f2e800f001c78143ad9dda3c0a11bc2370759133e7208e56899b390472e43a9875238aa247ce151c550dbe70a8e30865f0dbc70042239b82377210cc2191bad08266e08dd6800f0cbc1048223000e3aaa197c32f1ddd0826247820909b239ba247c3cf09ae39621e7c3ab09aa390a1d5c3a909a238b21d4c3a9099e385a1d4c36f099a380a1b7c229075237b2114c2190452376210cc18b0432370a188cb8b03220f3a0c4ca5103120c42141c28317250b2e4e6866302fa204434282ca863705fc54288210635064e45f819314a62b4c59b8b708443239434641c394ee18e2032c48f00c9068e0d18d4703860eac6af418b834608841b78d488083062c02043ef83160fba1dac3b507dd14a67ec8fea8a4f3f6c7f445259fb23fa2291cfb91f9914867dc8fca8a3f3e0411e451b9ec23dca28ccf5f1ee5145e7b08f708a2b3d7c7b8450f9e6e3d3a286cf0f1e4914267888f2489f73c4479344ef845a3be20e3ce63038d13b673281c689d738e472644e99c6e3932273ce391c9d13967068e208017002c6fc44dd801637da0d1c4dd0346348a26ecd1f1a71085e82382168463411410b4227a08e412a10fd045209506560ca8de083ff06546ef400b832a002c6f141b383fe37120cac4dd043e08c411381950366362a26ec1ff1b95136e0ff8dc6842f412410b411ba076046a020d02300810fbe810804087af407c1f743bda03a0fba0c5cff703150ed67fa818a87433fc41de437b9fde0e8211ecf8f047908ee7c6823a85e73e2c179837b1f2d0bce1798fa2845b3ad4116422b9d6208aa112cead04490eb67548222865f001c1d683b51d4e0cbc75e43b5876a3b421d6c3ad1dbd071e73a81c6843739cc10d420d9ce2083211bce6d0411001e26c8237000e39ac1eb8e7c800f001c74544d99caa135e71f84d59c52134670984cf9bfe13366f483a99baa08a610c8dbe844335740e1421987560ea411482211afe356c10c43a9875236c21d5cd4506df347c69a41ad995e06b211fccad0359085e11f82170756415210bc21720b908fe11f836f0756414a1b7c21720b5062e0c5900b06de40020c5c18b20290ef61de900906de3ffa1dec18b20250e861d0900706de3ff21d0c18b202108f611e837b1f3508f61798fa8847708ec1bd8f9884770bcc7d2423984720dec7ca423985e63e82116c22d04720cbc7644239876a3b62116c3ad1dcd08ae115822d065e3b12116c3b51dad08ae1d68ee4844b0894115832f1d8108ae1da8ed4844b0eb47714223844608941978ebe844b0ed47694223875a3b820e3c1c704460f5c7424223800e3a4a10dc23d04360f5c741421b800e3a42106c23b041a0f5c740420d800e3a3a104c23904120f5c73f4209800e3a320ffc1ff045a06546c2822483ff0ea46da41c3838608ac111821b1b01070e1d48db2835b08341d081ad0412070c0ff83bc8997186c5c14349a006158c802429b950a1d04407843a821f043c14d4249972a16dc124414782fa028c1a4412182fe061c0a3812089930f1c23e8258872f00041cb412b82fe128c0958120871f05f41c7431982fe0c62041c17d014e020a186cb8902820c32146cb830d560a32263c17d0595099e5a28b4704ce2e22260c1ab11c1085610a8b92883b106c5fe841c8833107c5df8418897f2e0c3708c35049d0ade15b8b8a897b162c5ca44ab90922e2224dc845171112664238b88892f210c5c443f387e62e3a24ac00111fd124e5548b90831b06345ad44918326175a246c6df1705122e36e8b82890b1b845c1447f91422e2a239c89d171511c64f48b8e85fb000417e40ab81562e04345446f93d62e3a236c4c9172111ae0bf812087eb0fd45c743f787ee2e3a1fdc3fb171d0fe61fc8b8e88cb06143b5417b82fa020a01dc17b007507560ea8b86868300141a0445389a22e42228c4cd172111362658b908897133c5c8416b830a05aa0e8c1d1170d11262958b92888714945c9443f8a522e4a21ec527172510ee0bf873484df09bc5c4427184e22e22136c26d171109ce1398b8887030e045c644398a5a2e4a21bcaad172110ce5578b90885f064c5b8437f86fe2e32216cb0f172910ae5898b94882f2c2c5ca441391462e2a208caa51721103e58a8b94881b2c445ca440b961a2e52204c58317290fb60be865a843b22945c5420f913e2e2a0dac89b1715002600485d8832b08745c181951ac234c46ab8d591ac61c046a18d471a6e06d468d80d71a3906561f6820f1a8634c469b8195036900ae7b1802b1ec9101e5c588b303f90d7e1ab835f02cd06762e2814d0339101606580c502cd0b665c1861905b1100e5b4845488030b8402b80f4852f0a5c5c843ff8952059a1feca2314562e82022c04502dd0fc62958b92877b0ef4660420f841e352a020c041205d0fbe020902a87db083c6a641ad835a33b21d0c3a119f90fae5c480a905c209aa1cacf13072a3c521cec17d07760e721f3ce3b10ae38f21f2cf63142a3d921f1ce3b10ba38f21f0c1ab09161bd407b43dd836205ba1ebce7b035639e21eace491c9638ec71e8e2f17e6389a1e9cf1313263c521e8c84117110f3e456889c879b053427c43bf972612c41c9c56104290dd6130839302ed075e0eb8b8685d306ac5c3856b00ba) (q (ReplayFast.packedGroup 6 0x6d65c581b5187e104a340c70f170519fe40286870b090d761ae893f1719186e5c48e2507ce38bc72244f78c32186a1d3c56109ee2ff427c42df84f60b7a18ec5990b190ba65c8874506390b6e16d82e883332e442d4830f074d01be037802d033114c629b853087ab392c1ea8e251c5d19f619383b10a9919e65c188bd0ce519de257854e8ceb176c1e881768ce72e0c5268619090905ee052817a8ce33db47f28f7d1faa08ec333c6411f8d1986335817689e3158427844f98ac213e22b1c1870ac5197e5c586c30ca5196e40b8b45162d1956187816e807b2e2c2b6803c8ca702c40568655171501e63298b90808f02a420d4035970e01e45c68b8700aa159c01a804705891966457866f0919195e2fc800302dd1956456856d08e5194e2498c4508651946001843102dd193e0a484f083ab2e1c0ea8bb503ad01e602e80788c9b0dcc21f464b971606ac170862d0ae917d65c881690a8a17d2324c2e1036d0a765c186190539016607c805901e9191e5c683d31e3918a652a8a5d171e0ebc22f4601890e17c6054841486cf1be41b3430587620cac182409b813605ba153cb950b260a9a2d5c6bb0eee18a42b44185830a05da2d2cb8301ae08722c4ca5114b62e8228fcb8f165617c219ccb8f067211c211fc23f0b55136e11f8588879f180428f42398b4a180411c437b847e0dea179c60105e50d261a484da846f140411b42258a0208920d6c349035a0f3c72e422b8a0208aa277c50109dd06561a48194800f06b41a48501000d0ea61a481ad07510eae1a481ad075508660d68349043119160d68349079e395a114c349035a08a20c5c349035a062a0d1c349035a068a272c00b09c90ed611f83b4808308fc02043ef847e0fba1d0c23f0741148e2d285228a431694290423b8c0208ea11ec6011f0608f2321c5a51f6519062d28fb48b831aac35781688abb296c21742d3922a0b4c5c742e58b82157424182e50011052e0a5846a8c7f059c0e6832b082918f65c781690c722414199463b804e392231cc9bf138205a231bc561029206da31ac7a3188a1e720ecc1d117c20762319cb930ace063c18a46319c760a3c71e462f972a205c5a284168c5b205c5c4462b9ab21c046ab45d9971e3cf418985d88c4f2e242e2814d04d918965c58817171600fc4668c4b113518862a281b302d1187e305861b917a1e6a30bcfdd0bf23f7a197c1ad06920cbc6e944438886307421e4615928e18265338a428c0f2e4c2a18173087d18160a681d689bb0e547838ee91de10ab649c893d02d107fe156845883672e44592890b0639002e1a484dd03fe374430181b3001507fe0ff800a8c07173c6dd45a597263eb42598fae869335ec09c8d7c847f0d245c941ad835a2e0c30e823e8a0314042d28b8e8c033e1c7c285ff94ba2e0a0d9c1b3032917f62af84f08bf72e542db82dc8bf32af455d81768bef0c9421284188beb241c18e40e781ce2e222f9cb450b8e107a2f8cb8f122a19bc1994339986a0ce2297c5610a5d131e34184c685472e0c45e8619054517be56782bd857a2e422f6c3090bd5054e4ab815312a917ae19482fc8bd30d1c14945e78e0a1c0c5d0458f84c2163c0bb45e589e213e4192807f02dd168e13085a28bc709840bb890f12b9167e2cf895c8b5f26442d745318a622e7a2f0c2c31fc9177e6f281f11bcd17760a185050525176e71d88611c7917667a285d79eae3da20d1cd31034517566f287f51bcd174e45e81f88ba33f7455e8fde8b9f37940f28de68b9b3d8c21a8f6489eb13d45fd84f88b971d0c3fa87a08b8702a407a45bb9c223862237c5950b190f4671d88651c790afe7b182bf1ec90446088810d08dd047624c811d07a116ce1ad835502cd16be30a8ad506a516b602881d08b573f3c16185251faa3f942c445a59d460b4c75245019d46245475244ff8a0213fa0dccb450d1206e408e84988b3b213c2ce45a382ee0dd4486859f985a256a21dc43b02d1167642a8ba08b373d6c7b645979eda3df22c8c55f0871163e487895881bf1e6c06f87a08b173f547f2419f833e05ba2c4c3b50742046c1de821f05c608c227fc4ff173d161e42981768aa315445c9435392ae315c4ac40e790a61a0424c40e39706184c4ab80e301ce30cc1a945858cc60fb2074c61512ae03a43ce42ff971e0954128866d05fd160e5c7891316720cca2c0c619159a25522becb8314aa18641f5cb830cde22f424643798b5a0de2138cb890b8a05341f540e381ce038c242426f84de2f54138457b8b6e171c20b4579971e0c3c21283fa8aef05cc19a453f84c2217c29f4575836a312c23f4573842608442a341978c1a065a2b8cb8904f60504139456f82f2059a2b6c7770eea05a22b4c60f032d15960948563829211aa2adcb8904fa02841374461880a11822acc6bf1706292433586f91166096a0abc43702ae0c722abc8ad06e608720f6c5390aa1079e0f381ed04c515561b9803c8aa712cc24e84ad17222c9c205408d811a2e0a139cb8904e62f0c13a455188862f8421c43ff894e0ffa182c30505f9153e19582fc85bb0b745ca454d86120bf22a5c1dd03c2098a25ac4b7096a059a2a4c1dd03c205ba230c47d08c1151e1b1836502cd15165418a8502d114fe152885904c11256541891d092914f67b68f6f06263d5c299cf3b1e8914b63cb87910825) (ReplayFast.packedGroup 6 0x107e70d841e8eaf19c426d4723800a0e7a20fce250c3638bc391409b9cb60832030c41f00c2026a386c32705f91aee03082428b3b031405280f48b17162c26d435384c20d4a268c61312ad131e1e4867688d73d1c7ab86bb0b3a3da21d6c3ad09a10ac615884c688af115c607870c813b02740b7412d825a11aa3aac6110df612fa228c45117211d4e1b384be8d0f205434340d981b2096a22bca5d1492115a343c6870c811cce35987328e1b297452484588b0719bc2c144319ec610c47b246519ec63d942e68651057d0cce33284c68297244c19941298252052a2dcc5c90b72103a145ce3b051638f237ac12908d50dd61e181a886a70d4c30983748307060c0bb404d94aa18f2012c0250099001e00384d08d832014263459d86263cea1eac85310a216744cb8176877b0ef4171406380be018a197c70d0dea0cba11fc3d5047d136e1ea84da89a31b0426841ad8dea1c340d6450f8d82143a17ac6c105e9001e37a870d000d0ea637a870d07510eae37a870d0755086637a82188c8b1bd4386864484531bd411441a38dea068a019c70d0065139638684e480171c340058e0d1c45046e1ea811a85c70f5417147518d823cca3a6c70d1c111d2e3868e048e831b0479a473986f21654205458394aa160a026c04d00751cde246828501ae115239ac6a706ce1ba2399c48108a91cc622b8bc708bd161e42885868e5f027407b404380861b7a396c40508a91cae23e82f08e53009c71247278d9a060c2fc4725972a06a410882468e47391c708848e8e43171427845b18b6216fc0f144cd899a083234ecb95164e1a72017c02f00720c8238fcb89029a09ca38ec4c3098a0fca38dcb9513761a8a389cefd09b23bfa1ead0330b8e40d20f4ce3507a9079e0f381e90191093e12d8c2b049d0a3e06b848105ed0a2e147828b02dd1c465c7890d07091c366fd82071bf918ee5c985430aa1114e5c48e271c6618ea103cb8b1032081c5c442a7972a0ee4153445188a62f4c2284709807205ba32ac5bd0ca915be3338fd4830306042b744cf899e08da383c4d504711c162f7843c8e072e4c25281ec824304b40904701971a159c1ac837e8dff293452e845e8dfb0b7c13a418b8dea062c5c146f59a36035c68e46f38d6a3c2a1c2cb8f14aa19bc1c245938b2612941538bef09791bb60b380a70829195625283c308dd18ae404880b02d1062e0c581a30c56350a327c5430879088625a832d0c9d057e4a5894f0919040e0c3818f04ad02ae081883502be02ac5a7822116a106162188a29030909fe5c8816f061e09fa2f8c5c50be10d0632a8263068205ba300c32d0b8a1802375c429013e10721a0c34706811b9e1068e451cb51b961d9841a80d701ac0b746e38bb20bca20dc2630bee106c04f816e8d872e3c33786e2841b1b0c10642378d8608da10dc6c3043513b636184ec838f1b0c0e340078d86001a371cb8f16560cca370c26908151aa63548a4d148506160c2816e8dbf032c02b803a886f10dc093c157024e05da36ecb93093a1b6e29d843e8097012c027826a89fb053427e4061883e018420a46d98b6e171c21546d78bde054c30c46d59706295430c848c8da72e5459589b308591b4615683528d9f0d642b3831684cb2e544dd826488972e440998505089516ee72483d507ce16ea366c5110a2605ba259c4b317251b2e6f287fd1bcd195e289865689272e4c2498bdf06751b263d18c2d0f41095612a8b8e8cc300140bb46578a22195a03ec07d08a5095633082548d732e3c50786b886332a1418c44f1829a13c2363c14f08751b165c6856b00ba0dfa361ce690d62399a0cac1951ba6376a360cf2b078e3ca221dc54508751646072817681e31034078854482970804258814a863f0c7c17e4493895a164221bcb910926316421b46bf971a0174240837e83c7078c0ef8b9e8c8319941f641b188fa06c21a2c3af08f20d1432046bd8d4e229a35dcf691ed60f947a884d48d73244419c464188ce117a275c9070b0107be4dd84ea83d307a40f782628a4738ec1458e3c87f32e3c1fc8bbb07f513ae59283dc89cf13ac2738e3b1c7a38cc7138bf31c49148652389bb1485042e242810b091914060088017039a0c9c23c841487bb2e542058c53081d02560e6847d012a0f7211ec23d0a01089611e8520841b08341124195832a37d2280c6410a4508b63208fc8845708ac280822d1df51ade1158ef68d6b08ac77a423b9efe08ea358c8c3170519f61af816707fe19f2310c621172117b61aa83b70bd901be0e2806e8d4b11e41a2845c8c6f061c31b41b983722e222bbc577172512564e584948acb05b42b2469789420cac2a641ed97260d3c0f643cd8b720f32253c3570d2d0c161a684af06090e5e25383b106120e5a2b1c4b10ac507660ec8b86860f12841e0832b060d15d62ba8b8a84470d24111442187621082351cb2b08191a865a2840c8d3f12bc25881668d3b2034205469b8c26256a34cc913167227c234bc4af0bd51a567be823a8d2718644aa40d781ae2e0a07ec9130b0103ee07d8bb501f90f3e1e785208c873da4179c6431ef20bca348c8b30d0909be010801917120b7c04e826e8d1f2ad47ef468d84de2e22345cd59020a355a342c20f18a211ca2cbcf5b0b2e08ea26ccf13180e3c5211cc4d9047103be4a180ee8d072e2c46288ab08fd)))) (q (q (ReplayFast.packedGroup 6 0xb4c2b38b690f9e10b45c188b30d4e1b040ac834506720dac1c5805500b606140e685f28f931f3c205436b86d60da421e87c908bd05665c181590c3212fa3e7c9c1137e15b45c187be810b0674042433f85a20cfa090c20102411f360c781cc8f97059c1b08120810b159c21980848f8f2954368c619057502163e38b890da202123e4c3c5087d181e4598606810b01742b38487065a0e2c04b8103172a205c04286dd172217745c188b3008b06d423981ab01ae011236ecb95102e2e0c45986dc8f8f040c0428b89172a205c46686bd17051b460818b951712205c04286d08f8b017423c8567065a072c3d582ad0b3d1b461e38b8311661b3e3678472808b016402280f88d7b22cc35e46bf8d7e2b3430787ab0da10a5e5c88acd0e7e2a1414b408582062e54169856716d218cc18a843908f2061c2f781cd08be2e0c1b88a5d0c320aec042427386c209ca397c2e117111a865ca88170d4113e60a684f88e130b8402e85670902101405180f900b21c240ed46dd972a2c942058a851506181e2e0847283b31204170805d172a2c945c188b30ace103c2068607150a2a0c2e082b90c1618d425f872f03b207c40f5c1eb02dd026604c86dc8f8706ac3df47c194a61f0236ec09109e51a8e5ca880d0d450ba60b986dc82b3186452a8b91164a2b3403c82e912a605641b347c196be2c84217477d8efa03d23dfc8b30d4e0ada3dec16f048601541c547bb85c209e236dc1730db506360c68ba08f730dcc18b47b7970619bc14e47b586e619123d6c5ef087110fe0c787ac80ff17bc21f407b80f601fc0ea47b3829e06da0a0c14104ed1ec616f82768f5f180c3b646118c2212fc0728634810b159c24086bf08aa021406283cc892f125c24d8c5117111a3e3478fdc8c9f03bc2c0462b895a0dd2081c4ad02060dd230acf5b0ede1d3a2fcc1730c9d1566456862b08e504b60c38211029204b2007c5b7001d025e048809707151406568843889eb050c28284f488670dcc18a43cd8ace18cc3d68314820712b45c181030d6629244dd8b6911660d642b383150872061c1b98555056e2c1c578881703562e2428085ef17061acc45982d30ab21b043d78b91079a10ca280c501090201740518001010a0ae430a86be8a0301742de81f70152140420240a3831e061c0b3840501450f362fc83cc820712b45c1835905a6159c18a8439030e040c2f784810e62115452e8371080a021430c82bb0d7d1cb6240872c8f5f233432a8b888f5b061c0b347ab80ba120435f89930715104e2398c4108251ea645786b308e51e16722821a8e9f1ad43c2473b8e9e1cec21d474781721d1c118478997061abc3c447a78d12126238dcb9516d21c6a1c2cc6107091e8e790850e8e1b133c1f386568753195c1d483e7099d0d561aa870c8f2f2e3477e83d307590f564ca83d48f2b295430682ba89a7134c12a4395971a3bfc1ca877889a7243419c41358a7604d42d484d28d8719d4001828a842f2954361411b8236085a338c5251e8a136c7ae867082f70d8c0bd854684773da411d463b869e18ea235c46b04751e4e2ed839e8e4b1adc78542d798760b5a2a1cd59052a355a1cdc5ef0a860e6a094c17902510a7e2cc83b3053d0cfe19f8952846320042c3882a843f087c11842498b6e1c94124461b8c36026a3c4cb8314aa183432c4787834608223c2cf0b0f073c843a547558772095e23387308377095c0dd452b9f8a3f4c7f383a10082087c118875b06f63f847f182c31f7a14aa20fce111c320dbc20f47419eba3db2343c47d015203ea200c40508010b8e7f082e28caf38441d584cf0e5205c2314c6ab0d0d0bc67ee86571fbd088623c82f0801f004c0078220856302cc05682b089db2934314422b89da08aa0e3c1c7045513be27684ee844f071c277411b8236089a10fc11b043d143e3a0850e8e9b1d047a5474b8e823d220cac1950e99086e730821a8e6737c43a542598d660f0c12c46d78d660962367c0d70e6510d621a8b8a8297052c5c746c18eaa2e0a147c6b3051d164e2c98b948cab081432a46978a721b5a322c6cf172507be0f78b948333008400e81988a5f12740b9853b0a5d17b633186c08b07160c5c7424f849e2e0a250c4a10bd916ae49e85aa8c6f18dc5c343b187621a5a235c46b0bb1028e05180f480870d4402141478112051a11bc3c30ec505c63228236808705c40214781835606d2397c1050e5d083672284cc835b06b410646598cb22e0a2c5c5250b151dfe019836e8baf175c11d477d8356104a11fc667047d1dee1d7846708b91aee19686ba87af35640848d5685c701041bd811b07ae089c17182168797121c1e54751921a262c4ad404788fa011a323c22d1fa9096606b847d04b107ee02f81fa81b3036424644d98ea2136432347799e0e1daa20fc41f004e39123b9c3af019210721bacb950b6e0dd23b8c4050e551dbe72f821a8d9b3f743668fde886b2004457847e830b10d40c2476d9bde1d2a376c1cd0dd91056328864287970f2c20a476b9e3a1d420fbc2e103ed1da6108821302cd1d9e7a28f56882b029420a435394aa0d4a3b2cbe704d91d8e23e840504b105ee202817a8eaf3c8428a8741079e3d242928f5b0ead1d860198e1a8ebf00cc247475d9ec63d942e681848eb70f5c1714185945e06120a5cb2502951d6614580050ce9) (ReplayFast.packedGroup 6 0x4d624e816f068e0c3c09a419f9eca17340cf469b901a2c9c215468d86b22e3233dc73d09ed19b6240805d00b119ae4e689cb0e760aaa32acc2b12b118ce39f814f071a07940ea462d86121132315c1d7006206da0e8c07917b6074222ec0d70d6611722f5c5eb17290e065c6856b00ba0e04362415797221d2459381568c031bf45c445f397162da4406865f0ab117c65ca8b69138a17ae3508c6b0c5d177e4068b27085917265c98187097608520e5cb8d08f2072a2ddcfe51faa199c34a83131ed90af656882bc8b7306ac1708b8b0c5a06d22b8c3a90f26133a2adc27903ae00c42f245059ed60bca13dcb8901521a320a0c27b028113d601e8b8289e7042c13044f1970e05cc2b085f7074613365c3854902de050c0ea44c7829a0b8413b406183ba07842a4832500c111965c588a9118a11fa1c0cbff0701118670c84531c6a16ea12dcb830cde292412d445781ae115220fc0af0e750aa604f841d00da03da030c0610551103e6f281ad037e0162204c3190c0d0fbe19584af0e410fb619585f083d73f941d081ea87bb10140a3438d8c322b343d241b9971223340dc438b972612bc2bb436d88fa151c22280a501f50dae4c8869a82e3389c0b8435582ce151c36f43239706295414642838ac20a0a186c3ff0f950bfe42d853e85db2e4c24e8561089109be774879684cf2e0c335808e83d70fbc1de821e83b319ec1f641ad9bca379c5c385df03d5067640b8416820f0ebc23040f9868e13fc02882cf020e03e2099c359051d00ce0c583491bb61db41048033083e38441d581ad0e52133201cc3590071023e5c18a550c32122a042c1330a0a113202ac487039501165ca8b2504dd00e601c85670f720674022808f0072076424e8b831166120402e8b9500aa1b5430c8a550cd612fc042864b090201742ce856706aa10fc1f840858bde14e429d82d10f3a03940bb890d010907de07786a8833b00e424e819d008a07645ca808f17121892022c039093a035c133805d03ee099c0ec8b951712205c240805d01ae00e404780550ace1b6c5c188b3008a19341f8877d06aa029421f40458d5622cc0ec8b95102e017401c808f0ace17bc29c861914aa09d41be85c709ea0abc0e5832d05120e2c2b6804484eb295430c82ed120a09d2176c6ab116615b42e081150f3509d60a8895484df151420542678d4e2e0a0ecc0390c8a061c0c78247007207642ca8207094a102440b8655171101f603e846c84871d0c11841d98072023c3da8b8311660f0c36740a38d66155203cc1ab0f6501de5c88077070d00e65c882ff05da2e0c03c80a3090201745ca8b25011e159c196838b071a00e4459808f078e27044df86010ada2e2436b86848073076425984af07ba00e20eccb95164a023c0ce8b89102e0f7436e840d15062a142b685c10aea20f432040a3890201745ca8b25011e159c4d986a11712053417080a3096612c4257840b0b72081c137830d0e12090c191838a81472e5459289b3011e1a845c482e1090201740ec8329014609e20eccb95164a26cc04786a117120534240805d0ace099c13a838b0eee0e340ec407988f20bb45ca8b91164a0db4259808f06d6103c1ee8b890b92102c411820717060bfc2b3832d096212bc0a684f30ab6115c3e1856d121601e428885130f79115e2ad8b890ae209ac12180a70716016c0b3436b86da2e0c35382ed172a0bfc04783c7136627044df856d087a2e241b587c30ae211e42b3832d096212bc2e286ed0d76016c1c5443d919a205c35e436d97061a9c45982ed172a023c0ce8b89007d0dae103803c86ab0f041aa4369840a38921a2c2050d190bb625682ff090e017402a8567001e0cb4263838b078610e41b684608027004c00b82ec867f0b9c00442ff9722244c5668b8314aa186415d805d090e072a176c4bb079909d63508b89172a13c413385b9081a208c2a24265916a1f02110c5d50d9605da0c2c8ad0e921e820acc66d105503f63fa8464811f05640478645031e061c0e6408f970603f45ca815916d20d642b38b910442023c2588479078a0734196843f00b60dfc566843d080a1b7c0ff845709960ddc0c2422182b20d642b38633062a061c0e6418592260aea0acc15906b203f45ca8b6900aa12c4253872c82b303f45ca83590ace0c540c38b6900aa17ac396410396560bfa07ec0fd16d218aa07ec35900aa0f0c11080c501960d0c1aa83cc812f295407e40878bde10e2042c2bb067e0bb2039cb830d4e22cc168807280ef037c3934073970622cc3a9405586b2159c02a848700ba025c04280870966040c5ca80730ace121c02e8085010e040c5ca8b6902b201dc1b5832d071501de1698103172a0a5c5c188b314aa186414687c480e712745c88b2500e600e41ee83c703de121c043832d09620e2c20283690d4901ce5ca8b91164a12cc0398b9513822e4414b8639065a1afa039c3dd0816081c1384039890e01742b38b8901520b840fb80f701461014039807704ea076c01c82de82b312a432287cd0e5902665ca880d16d2099202ac055093a021202ac47900aa2e2404284b302062e54169856717222c9403c8b8311661a9c36081590b8a0cb40a684f30132144c39380190f7901564668103172a205c04284b3093a2e4459287c902062e54042849d17222c94258832d08f2233440b80870966)) (q (ReplayFast.packedGroup 6 0x2e520b6c5c704f502ae2e380aa825705b40954591818a1642199c9c10665007e00f8b868dbf032c39446b181ae1ac2174c2e91725182649d86088cff1abc32945f3915a17ca31fc9cd0cfd0e1e2738386838f1dbc0e34387870e071a1a8c3510dbd181e5c48e2507ce1f222cbc2ab0c5d12d6094863e875712d42a7412b829204aa14bc3ab16122c044dd89c1137e2e4c27a872b052e15cc2ca825c89eb035c27a43ab96122c044e089bf171615b43038b8282e30eac0b8423f9f7e145c1e78597047d16461dd81468663023c198859083a32e1c0d5814f03a105c63868170821b17fc51b845a81e703cc08684988bc7098439385e28e1f17bc30c82ba8a630b3c17385308b471c5438785a28c5b175436585a28b5b18b45c8430b971e0ebc18541f1970e07c45c382e10b5912ae5c9856109551b5e5ca89b3168a0be20f7c4b3095a07ba18fc79d027217bc236425d87860972148c53b02e60fc2076c0ed05210c0e24e836306060c7a312c4b3042913665c586a70c490e565c18619021509ce5c4814d07de09ca0dfcfdd1fbe2aec288802a837b0e5426c876a8337158436b40f5837e06f407a406580ca066a2c6c599095a16323a9c00107991bde267801d0d961d62324cb8700ba15ac324428f97160a3c45784728a3f2e3c4d9851e8ab72e544e685ea899b00e45c34333903a0cca248c55b0f3d0f76483816885830d8c1ee85468047169c16084690921007e0b98023003e006c2b084cc8deb12ec37a469197161acc348460f86c60ec2056c0b1015a2b3430786ec850321841408b888dcb3d8c5128f64863b0ecc18e46a3972a26cc35141eb8cce07aa0e4cb8d08f20722362cb450f4d142658d8ba086ff2e3424086c486af2e34193835706fd0e1e230876e824f049c1c344fb89f614243898f0a8bb716dc37243699c920da471942098316082229fc68914e21bda0b2c8af0cde2ce43424029931e26340b280290a7d1346526893b07a10d2e428834b09a10f462ed83d10bc70984268c4d10bc519265c3814d0c91184e35a850d1e160bd43ab436b86d6264430987528c57376c3b6434d8ede394217ec34d05f9179631585e503ad003e2b5800e8f9338cc72447c595662adc5d047c187ae1d623bccb8d1dfa0f4c3bc45fb972a0ecc2fd402b8d9600aa374c66f0dd11ece45c8b5f0ab90d9e1b387b28efb0d643be431d8b6e0c72175c2eb17291ece45787b28d8b2e3419486c48f7f2e4c2af87be86772e4c1ac833a8f7f0d6418a411d97122334344811c836f2e1c02e8b87029215ac0db47bd8c321e620ddc1bb17291eee48781768f4b1d243d247b5972a2da44e28552850f295414347b38cd2093a3d4c56d0f432b343a484f681d303a40bb47978d16175439181ac8f27198c246477d88f213b23b2c7750cf51d8e30c879a80e72e0c4598619064629543e38289121a15b40394411959a104208fc11f024a20aa3aac3730629028e0518b8a8ea731644ab45f38e921bb21d2c9d113a62e2c2b685f281c318dc1d280db01c2107236bc49d07e107ae7ea852703d5156e625879881432e1c0a6856107de028421f855a8c7f171431f4639970e063c02b863a8b4b289c0bb425d8b6e0972175c5b705d5060e0c18b9289930524149443b87fe07b20cfcb830afa22f43378c3d011d060e5c58b830cde20343a485d3138226fc2b688ad136626ec1e3847d03060d3c26486d70e6216942ff86590c1618e421d817f105a10141f68b8883072e0c04b86d506ba115a077c0ad01de15a201ac035171900ae2ea81830359000e0158003033d1d1e23e877a87830d8c1e084568817102c5ca469d8a8a1a7239dc5b7076617da022cb95137e0112394c365004906c605281b088171514593840a8e4f31644ad472181ae11f417b47098a760bb223ac47508c6116a2f4cb95137601122ddcb8d090e0cb4362451b893a17a2249cb9306b2124a26dcf451eba146c1e785250b76136a135c76504d515a63bb85688dfb2e0c30c893b17061acc45983230ada2e0c52a810b05a21e7413084bf121a257a376c56d0f3512fe25f810b0b2110be52a8b33159222e421746dd972612c418a46b18d620ada1bacb95095a0dd236dc34f09551a36331824e8c0b2e1c2b086048cab19544ae447b81ae11f422d445d88fa1172004c47b0011072e34681ca8d9f11cc23f8b87035601740db83728d8307343b14197927a065a238cb8f016e02f412889b308e11af601383d1171109b6233826c89a72e3c52a84d286ab10fc1aa46078c0e2e2a1e6c3cd17251a160608746849309245ca42ff84061af20b2c16505fd18ee3dd8b8680ab01545c642e98ac20ba2009c013172502160428b908bf31efc5c544b78f522e2a096c4b7025912ae2fc8b92842f085c5c744a98c762e4a205cb950856319c20542f985f22e5216bcb8905ae12aa132cad304c9048625481208c531a145c54425936a18a20cfc19f1ec5104e1a78754803b007400c81ac87f32e2c40688af08250c2e5c7830b084a0fe235fc9d30b0908fe5c88fbf047d1976170865c8d7b029c1ce465d815206c20ecc65d03b11aee5c9831517be10e219acb93081612cc19a46a9887e0cda0cec19d172915665c5856d0ab113ce16982ba8313285c531818884db22b42ff8b830cf618642e084f312ad01a6034805304d91a96234846309fd) (q (ReplayFast.packedGroup 6 0x12742b080910c99034e5c98539019a2e545b486b306220bb2066c0cd00a6034c5b48b8f115e221c04c85fb172103fe168803681a71acc45780d31722293407f86b317260c4407840ff8b021864483803d0cc61232078cb93095a0e4a069c0cd171e1acc52680d3115e18640788b930d261902078c6630919034e30c8b9307661acc4578b890b260a140fe86530cc61a4c0b440cd8d6615f204cc74906fd01565c480a90b7a0d12029c05f00a60d7449d80551725014e0d5805f172605cc02988cd04f22e22029c053172605cc5b48b950356017c23e859d00c32e4c31b801680a7014c0788061078e0f0c5ca844f16560cd2030c0f10356017c03088cd171209e45c9406181e2014c35981ab115e017c23e806101a62e4a030cb950e36026429085c7140a12cc06680610641034e06986b300a62924068866f03a607ec0e188e308fa03c40d588af00be167407f80f10a76066a07fcb91122610bc0b280f101fe05fc00b416594861a640b180cd03821a04462816512ce195456182a107fa16920e9c8af0c1a0a120e0c4c10262096a069c1ab00be010a068c0d301a1010e23e80430b3a0d0c25440d181a219a2066c09f07c2041412d40918c6e0932029cb8f075e014c2238091019a07043598b690c1216ea0e0cb9517b60cda066cb8f00a611a42318441019a02420acc749071903360ee81e10b62106a048cb9300be06ac0b9832080cf2b341c34053971e014c5b48b950b32014c5b48b93172a16dc25684bc80a72e4c5c7805f019a030c0338053012207740f0837901e206ac13c8b8902b209042f885c708fa106a0accb8f0b522e42048c0f103560c82029c06701e203340618b8f0d6622bc02981590a9615241fd857901222e445c98b95164e09042e381ab00be048c20c41598356017c078832080cf2e3c2cc88af0d66056403381c1171e152c066861d00a60fdc1fd854906022e4c04482330d360d520acc1ab00be03c41904053971e10a402983f680cf2e4c5c785990356017c07881d3171e152c1fb82330b6e1632029c08d0356017c0298067049e1bbc23e80f681e305d425b40cd971e06ac457805f01e2056415484b702ea0334162854b07ee0b241bc8b9104822e4c418827917110b1602f81ab096e05d41904241972a177c20689d30a8905660ac8b9283c72e341968487070105665c78599115e0aa40b98b8f0356017c1fb854b064103c60d588af00be03c41548159172622bc1548b8f0356017c0b983210a9616641fb415983c62e543598609171a2e3c164854b02b22e4a0f1cb910be22e4c5c4817304f105660b982c481e32e4c0f188af055212dc0668175171e017c23b854b05920fdc5c88379046a169c2d08241172a06ac2b082790e3e23340ac84f10b8e1b64078849888ef12dc0ba81ab00be0c82154c08d0509078e5c788af0552152c2cc81e307ed0aa625b81750356017c19041e3811a0a120acc2a9091211dc0f14111971e04440ac449592721252304c9c50c11117e1e1845e868f2e441a384508007000c7e144dd8f06137435a41eb9eb6145c7b683cf0d2a07aa13fc44b04fd1f2e1fd83f51706023452e88af0919040e0818b8e8f932e1c0a685c5093a01bc135469d8d3a2e523d3c5610a351e7e34581ac8d1b22bc34647878c0e384423046e99726159c35d4681971a0d6401a401397260d640094669915e1ba2208c4111721122e5c186810cd2122a3c0c59500020974109876c8d271654000825d0d2615cc12e469384261aa45c345ff859217fc3498b828edb04b42a386a88ed317bc176436786ce2e0a01bc395006d0e76052839c8c1329343044757919e10d2083c467020d180625982150ac22e4a041c203010513f62b084fc892b241c24a409d97120274300449b83222e1a0a5ca550295126624c81d109351d367ee8ab91fbd1d2e5c683590b751cce5ca89cb0c5d13ee3d185b309f51ca635385548e4f1e1c3af47138f061ad42d9c7131e0d0dfe5668762802f2e4c2a38336802b2e3400b80150b660dfa228cb91093a1142387cb93075e2e3c5c580388c4f2e24054827117ce189a386c7810b39062e0c587331ba6082237ac4810cdb2e345c3866d006913963bf86e70136009e01384e480070bcc0018f688bfb1d7c30181ee865312bc19485fc8d6f2e341af85ba8be715442bb85ef0be62e2a2e4cb930ac21722356cb8703ce07521e5c5b7065a0f2a320c64117151a461d985b70ed21632229c32f08a519062b6869083eb01740fa43d587aa161a0ebcb8703ae074c0a1805104c5160e356864089cb38943af43878c3229344ab43859c5e1e12026c04d171d028605087331ba61e1a198cb8f12262ce41c28582838f13941c3417980160cbc2738453038d0496092833081c305e4070434b90a60d2a35acf230e95143e791874c89f73c8c287448f9e421d321d5c6b709f50dbe35b8f0c86931ad427d421b9c8e086a04dce47013506560ca8e1c865f065470f400b832a002a111c32f06dd07be197848e838b0cbc70d418b8316088a0d1c18b069102860d1822280df029c0504065802a0eaa031cb6903dd00b60e2802d00de0194031447b8d6611ea20fc81b083d18463088b828cff19fc5c546db8a721c3a148c2911725066e0cd8b928d3705e437a45df8d362e52022c0b3008903be36d8b92815f02bc077427b8bbe) (ReplayFast.packedGroup 6 0x3e12d8b69101a197c5c186b3172601e4457800f01e2083c52680c317221a4a12dcb93172a12b42db87b7171e0ecc0d4420f97061acc457829d149a24ec33184eb0ab215b42b4803b041d02be5c186b3053a2934057866307ba193a0b2c5d50d96096a05ecb830d4e02f40b243119ea214f41808f5a86073d4428c85151eb60c4c79d80548603123c2d9850e85db356438a8d5683d70eac0eb82f503d50ba6054847d08010b16062839c855335646ab83d70e2a1d720ebcefd171a1c9414d41758946132206ac54b08fe11cc0d5817503ad00be028802f01a906f67798f070379001e1e9800685430ebc23e841a850338f41408e3a853f12740f6429b87a61e0a14cc71d05d90a162a286d684f72e4c2b0849d052109ce3d7818a84b719840d642578ec2186c728424d971e3cf4189870684870cbc1b4834c8483133c13742319fba3f7c34786171572179a0fec2f500aa145c1e78670801f2e341e5800f0d6d076e2b0817303b504467748110818322b456687a4817302e4060824283f736ec2ea872683bb2e4c1ae8939055a15442b6873d0bde14ec27b41d382420b020e8c34f0245070e23c81c0827f1864296813f0ad907061ac82f683770a7c25d84b907660b043b84179893605cc04c4165817e0d9a0b0c1330aae1912088c45302f21dbc309405f8b0e044201dc05f035600ec1038801101a2e245c9863704f2063c5ca84ad037505562c8830c824f0d643744111872205da081ca51131a255a07eca5d006d03b635980ec81ef2e3c4d9810281db2da430440e9971a0d6437a40d381ae11ca067c5b509060cfa066c72509b9025e2ea839e80ab3bc402a40918ec21e5c0e2407f8ede0d2437982f5047e1e0c78989931e2901e65b480a280a7027c08280f6807706ac02f8b93007623340298b9100f2221c5c488af04f205cc04c4079807623345c48b930356017c394827880ab0dbc3894053972600ec46681ab0f922e2201dcb9300a606ac02f847d0b3a00ec1ae805500f22e440488097019601fa061c6190f26156204bc09700a611f417b4097971e15f2048c17306ba11f40d580d70d562214395866d055a2e5414d856103a101e602a803b06ba0ba202ac03b019e014c02f805480c318dc307840480b3183c21f40558c320d7423e88af09da01541ae847d09da18640d5859d172622bc02c81ab08fa16745c9856117260f0421f831680b315f45c783af05ee032c39b83ff0cc615442f78765055a05a43a98b8c80ab2e4404c8887110a1dd42be8b8f075e1cdc33180ed055a016434e403b972600ec443805502e601e45c9805502e611f402f81ab0b3a018203fcb930c6e1a7c2a3857680f32e440d588af00be1d241c681e50641015601d88871116014c02f81ab08fa16745c988af013218645c8857d171e0ebc03c818f07fe015203cc47d0076017c0d588af110e02645c8859d00c32e4c2b086370a8e0c5a02cc3c308fa2e4c5c6870106b2004c193872c80ab11f40b9818717c210fc2a38357010e000439882d104d900ee02f81ab08fa16745c9803b0c6e151a021c749164e2b34342858f017e08c201dc03b08fa2e4c02f8043172a018401d8b9300be0154188805880c32e443a48b2700c22e445668b950356035c35786ab110a170c2fa854506322e2441c842a80c30c445c88097171e0ebc4578acd164e15743a481ab0c76158431b85bb06422e2403c88c5119e0c6c03084050cfe19dc2fa82d30cc6195412f83d51055018656687490c3211f406a8299090a00dc1a587190f8a03f202ccb930ac20c5a02ac619035611f42ce88af01ae221406a8059053201545c7848b17260ba41d8843f03360c8414186970b9603a202ac47d01ae0a6430c8b93115e19bc01c8b8d05d2158431b849d0bba015403f818f087e0734181816f0212023a02ac2890cf61702021c05300be06ac23e859d17260f0c22b831100c100ee021803b00a62e4c1a781ab115e017c33f80cd01a611cc02a88af00be06ac029867f019a034c5c9847308fa1674048405597221d2459380550cc620ac313882f071e2e3c31b8305022101561a7856d000201145c787470c6e1012021c375172500ee0298b93069e017c0d5847d0b3a22bc445888700762e4c1a7847d0826117c021870315d62c045c78a5d1722184433781550e92092c415858700a900ee01d843b1722049c5938749172606ac457866f0306174c1258273106220bc416827b0b0a0c6c2598a8302d2030c2f94127971e048e1d7825680770d3c23e80cb031e00ec3bd845909962e3c52e83ea822310143a340d397260d3c23e859d01ae1aac3bd8b8f01a22e440c1869c81a32e4c29c819b060e10fa066cb93069e11f4457841308be1c0c5c7825914ba2e4433782971656034432c847306221d24088882b0f1a180409340ab971e3cf426d405380a60d7449d85ba80a703345ca8b6900a61acc457805f17260c440698a4d0c3202ac06980cd172a2da43598b930622048a055cb910e9213ac2c08b27159a1ea448787990cc602ac08f873482471acc5b483a5149a2e4c359805f1486066c0e585ef12ce0e1a069c0cd172a2da43598b93062206ac02f80d3119a09e45c440d3819a017c0698b9117262e545b486b3062202ae5ca8b270e922da435981ab115e194c1d282410d3a058409186630b0a02ac41540918a72))))) (q (q (q (ReplayFast.packedGroup 6 0x1643e180a704d501065c48b93033614dc120403f97220264593874902f200fc2fc8159035623340f28605171100fe5c88acd0eea1ddc2fa40318c3222bc48380610532097c046804280132e0c4578131101a19fc01686a7008202cc03e86631726155401f8b890aea06ac13c8605006205342e280bd033e1a3437d804d172615845c485c500120534353880d0aaa0ebc0cd853703ce0b24034851a809b2e445938749159a09ac415806f096610da020c02d02622e4c4068b830d4e22bc01f8b890aaa02b40168b83115e04c4353880d08e6101c33f827b0f221e2c0268040815b02640cd85370481017e29c819a809b2c9c2fa404184f62e42016c131170600b45c88041171e19bc0c1814a8083015400783af005a2e443a48131164e2e4c3a5847d101a2e0c457804103a22b3402680d70d5e1aac449847b021a1c842a285f500c20d740ab841f06d6017a026cb83172600b45c888af001e01040e88179159a18640988b5f16ca1d24593874b08fa1584406804d02fa198c4158685091a21544298a5109da0d741b285470b1e1a7c0a481cf07e207540d38798809b00b40988b8301322e0c0988041001e0ebc0168b9117261d2c23e856102e603bc05680c501961a7c1f883150a8214d40268546815b2b3430c88af0806116c1ae806101fa15b420f82b702d200ec2b4409997221d2459388af159a02b43b285f480830ebc0168b9117261d2c5c1804101321aac23d80610f51026669881a31ba6376c139832f170601046dd8d43041202440f4800b09ce39443b7822b0262203433f800f075e11f43758313005a2e443a48b271f7a2e4c3a585611eea22bc7a885750c9615540b184651fda02640be80b30cc620ac342885510a620cc41782f10c360e3c79e807d08b6032c34f83f10bde030c182841302ce405c0db8fcf03d5030e5c1866301662e443a488af0c32030c34687bd0b1203940ae858f02be104204cc131101a2e0c5c985550c9619fc00783af08fa1bac0168b91164e1d2c2b085590a8a000436c806108b6031406584050d3e05242f2407d97062974061406194ba119c49c84ea80832e0c098880d0cfe003c1d7847d0dd600b45c88b27115e2e4c03080d70d5611ec2a28a5d08ce1b6402084f10d3a06ac09f85b880c305cc5c1867f075e11f43758b270ac2192c23980d509e21e3c20e86d9096615141f88663034e12341908a5d01b6116a02ac72f0c4d01360a483af02e611f42b081d501c2077c17380dd0ee5010623e872b07820d94348402d97261d2c2b08131101a2e0c457849d005a0a7c1488619009a34c40d18b93093a003c2b0802d052236ec0c5832f17060a7c30c874b07a63ba47f685dd1f9e0b0c7ba800b115e39447a88313075e06ec77e805511260bcc39080991e7a3efc03083af08fa1bac0d1800b03160cbc27382271a863d4439d85db035a0f5c114804080c3405c10740559ca22e0c698800f02623f3c5c98561093a177401681bb053e15f403e831706ca015480b819b1e7a3bf41d7831303460a446dd818b065e18643a583d31dd23fb41618f7500163d441078fbf098a130c3e58423084e098c2988060809b2e3c3378b2b0f120c8c2be8a55009a0774449873d0ea207e409286c880ab2e4c3078690805b2e4c24e800f08fa1584098880d1706096c06b8055069e14e43a3864d171e16e401c829101a2066c1e280a50e1a031c0d8841d005a01b43d340559706096c3558131101a19fc5c9849d0ac222bc30c829102b639447748d310346002c5c9849d001e15841488dbb03160cbc27382271706096c35580d70bba1d2c23e8d43026220347ba83af0dd611ec52e846908c601541d7847d0dd6183c2b0849d0bba033c2ed872b0f0203e402883650ada05d4386816680ab405c02a847d0ac2064402c85b9014a1c340d881f5005a146a02ac19b0bde1b6c3b285c1027a04ec2bd82a107ae19740e286070ede3ba41a4861905e63cf417a8b93075e11ec2348a5d062612742b082911fda1aac3a58f51033609042f7861b0eca01542e082ad09d608fa0adcb8f0cde2cac0c98a55011e18f43ba873d0eca06d42dc81f90d922b1c31388cf10aa04940ad871085e72e4c1d7847b14ba12742b082910e9611f41ef841d014a01640cd85ef0eca0a242e0425b9726158424e85dd08fa04c44068b830c96155430c857d171e0ebc375806104c605bc18785a90f9501860288061005d01f65c9860f075e127423e880d115e061c2ab817900b210140d580a50362100c22d841d04c614741ec83db00f909061d7847d0ac2053417280a90d5a1072107c4e7044e143417a8515079e162c333869503a63db430386148377003c1d78b930ace0d641cb872d030e0c5a020cb8f06263cf47ba876103d21dbc1a482f50a2a0f3c29286f30f063d6c7b686950cce3f547f283a10082087c3ad837b1fc23f4c7e182f30bb21dac7838ef10376186a0b1cb650ead04c61ba8b92815f08642fe8240801f2e0c12d880d115e0bbc0d58627001e096c5b4880d0cbe2e0c35983a5115e0bbc0578b270d3a103441e86be815f2e0c359825b16d220340578b93074a154c03c8561172214e41f840af801e2e4c12d880d16d22e0c35983a50aa622bc177803b0cbe101c03c8561015e293433c861901862e4409889410e960fc452182b50db6058c530813d0dc1) (ReplayFast.packedGroup 6 0x3d141e780bb0e8209bc34a84d7054507ee1ae80f3062a061c202400d8c1e1a44006876c806700cc05f86bd041a36ec6988b8303f609e204bce111a6236ec0c58e19170608a404b84e48393126c2fc41419e7a3d145ca81c903762da47ba40f386ba24ec22a40cf81e6093a04ac2e10152033c0a08094827f04fc10c41e7970629542f786db05a21e7448684be801f231400740339b7634c41048e11031638647178d430066007436581650eb200840f3820c806734c41048e1103163864717803283933cf47a28517171e088c0768f75038905265c188b3075e1c8423d836d0b46023c1338261029101f6114807c81ff2e0c30c80fe827f0a0439140ab815604fa02dcb8d0ad6016c1ad81c8854b2e1c5c6805d03962e4a145cb8d002a0ee41ac872c845338446dd818b1c32029c114826b8dce18c40fbce1109ca1b9c35e8164814329ac4e281f681371554322408b971e026c0458429075e0b4c2ff409b971e16a40458429075e0fd2019c75f0065009e0d18e11032a350c05084611c32009c3c2826b045100167088d43014238647178d31054a1b9c04d800505160b9e1eb81ee804f38443bf8026854b028470c8d31170638bc373809b050209e20e0cb6909020702019cd431a622e0c10682a50065060e0ca80e8827f3bc42cd8f070d2a1dac3b3813e82c70c040c1853302c50b8e18f86c88593120420282f684473d447a28311044504fe28b8643079e04fa131c2630b3502ee7088d3104121d7c05d8b8284370a042918650804f1e14013821a850b2c9414240079ea23d147ab86430a0a173421884d5035a001a0fecfcf03f90ac661a84708327135c0c942a985a60ce2111cf57044504fe7e1813e84c710c40d6419383260f9413141939ea20c0c26a83cf0a0a064a152c2ed0f8103f66a18d311706166c07e8f571e8a06f4154817084a3094426942a38c86064a12fc3d702e102ee2b880bb04bd0a865c8849d0b52082410c8dbb0d160f5c29d827e853f244c56687c6841f38440df86170ebe1af4267415f9f8a04ec10741578b8a0ebc23e80a905820bdc3988405065619dc1ec84208007190c00186471f7a0b0c0ac40039f8604ec14c800302ad04fe09d813f02bd001e77e800717190a667e7852885231344566420f9f9e083a13cc39f03dd08ee79e80311e8a3ba47788efd0de600fc7df8b8f04763f3c5c882c31f7e2e3c5c680ed1eea0c4c34881ba84773d44181831106261a4411d427389ca1b9c10c826b87ae0a2a131c5170c860f3c0c9425f9c22133c3e0817084773d5c112823b02b5096e18981ba846308c40b74241972a2d14369414b9fa6046c7f3814a83073d441898182847f08fc7a2415b9f9e2e447df82c302b5077639281dc847f186c0184231864a0d02116cfc3043e04ec2f0814a84571dbc01f859a830714540c14223847608940ad41619dd23d445c680311de2077c27d831102220582107c5290a5507f62b78fe50742145c32183cf1f8604fc7e982e283d7133c10c875e836f06dc0c541e78ebe1e7c2fe41df87a6123a0eec3d30f45000e7e78fe51fce3f747ef85d11fa6144c0014183879e060a0ebc73d0d91071618985170e820586112816082bf03840af41bb8a2e1d040ae41b78c0618aa0acc52902b1064e7e1813f024e17840abc0e102ad0646355863e8307166c0b041759dfa2e341e9850c80fb3ba403e416382223d5c1e780fd02c3149434a80e10ade057e08d8fe5029505761e7869502b714942b7815981c23f940abc21f02970e8406e414993be278c2cf413f845a149a09dc22d1fad04c63338526824f199c7eb41119eb6146207ecf5b1edd002e00584e881d3002c27340e1a02e0ed206ed0170779036e2cb8b9481ab1aa45c940d182c62e2a067c01105d1017e02f8b92819b05cc38440918142024205cc8ad0171031e0938b928187052c5c7406587920192059c9bd0b0502c62218b92814f029c11140ad89361892011c541004501160588044815703340eb40a783160712034c8cd0d4e01a2018cee9006102665ca8b450d4501fe1ae893b0e6101f677887791e8901be0f8818480d3188c37d853e80c32e2471283e7070901665c683d31dfa1bcc3d18fcf17220b0c7df90191de21de418080ab07ca07f42fd8f3a809b17bc22440438bde14ec27b4041893a1714192850309f900fe7748b8d1dfa0f4c3a740319de21de2016c489067d003e0d588cf054a03a2004c02d00122e3c0cf4009805a04c40078f751a62068c72883131ba63fb46ed8273001200c401f8b8302fa34c47f686a71726158424e860f00b21efc18b819f0d1a0d741b28f3d0df601045c9829f171a18640be81a30016374c6ed8273065e139c77482271dfa183c3318313115e3d4415880431602405c186860700fd01061868b88807f2e0c457880d0cc62e44593874910563ef45af8b650d4e34c40d18b931ea202f40cf868d05462b340bc8f3d0df608c43be8437171a3bf457f8afd0c023f3c1e990170bda0442018c02d02622e0c4578b93007e00b40988b83172601047288d31034600b40988b831ba6376c139800f17260a7c0cf8fed075e1a9c2b0880d1eea22bc7a888cd056e155c0b0856d0f72066c3b48b8d1dfa1e041ae8537202e00c41208d310346002c19784e71dd2089c0cf8f3d0626181c03f4041971217140a680410322)) (q (ReplayFast.packedGroup 6 0x145c58b691eea2d940148f511fda0a941e98085170e00e477e8ee91a62068c7088183032a36ec0c5846109de14340068f3b05ea2e0c30c8a5511660a341328d4317220b0c7df85ef0db60a24486856d03ce0b443ce80d7073e3944114876f1de20c0c0188725079e0c447a286951eae04c403e80e1043e03741d08fe5024e3f0c32186e50706073c15f4005833610e40c7818706c6151c72881cd080a02943b7807d01f61074379803f00da020c712800501ea3bc4018826f06223d142358192810710142e28361012901f62ca872b0ae60972014cfed170e2e4401480830336126c03e8b8717223fb40148083093a16542a8857304b901f602a8b8b010a2e1c01c800d1e7634c40d18e11032a36ec0c584611ca21dbc01f808317060a940768f7507ca26cc1e98efd1dd2060c277850d05ea09944598d4317220b0c7df88170c5e18a40da8275119e3f3c563809d00fa06ea041cb8317160a940768f75010a0f944d983d3170e00e477e8ee91a62068c7088183032a36ec0c5846109de14340068f3b05ea186452a88b3051a2e4424e8d4305863efc2f786db05121bb4169890d0ada04e40f382d10d5e09d41cf82b90e72029c22685030056009c01f8e51045200c46e98f450cae1d04137869509ae07f2014cfed170e15845c8849d01062e2c5b28b83054a02145c3800d0c322954459828d04ca15845c8849d0bde0a242b681e705a2035c2e0817f00520d7418a818f039a11f40794083833610e40c78187039a2e2c0428b8717062d9430c82a514aa0d7415a81870a8e0d8c0418b910b2a2e442b9825c81072e2c0428b870072003479d8d31034638440ca8dbb03161184728876f007e2e0c1528187080a03b47ba83e507a63bf4774818309de143417a82651166350c5c882c31f7e015423e80a501f6025c6ac808f0452023401880831e8a38943a080f50d2a09bc0c9409d9ab2355c04bc9b3020a042438b8295068e082c58d82a8805326cc5c1861914aa0ad42d7810306a60944133870b0a1100365c885a917060a945c58085093a2e1c04e8b830c322e2c0428a5511660a341528b870ac22e4424e80d318aa00341db83bb087e0fc418b876906ca0a240aa856d012d00365c3805517162e0c15280ed172216a40428b87093a2d140148187093602ac0068b90815702ac2a883630a8e101405f40d3970e01545c18b8b054a03b47ba808507ca26cc7f683d3170e00e477e8ee91a62068c7088183032a36ec0c5846109de143413288b31a862e441618fbf102e2d1406989b3170622cc52a85ef0db627844f1865b04ea1b52069c1990336126c2aa8e51036a16e4069876f1ba6233c37987a3001a0674350827516363f3c5638543045200c40ef81bb1e8e0eb40b8847d081d027630783af08fa1bac04e83af1722183c2d48b6901f2066c0c3843f080a02fa04ec09d1706186452a85ef01f20a2437e409d8332112c0cd827f013a126c21f80d70b7206c207cc3af08fa1bac0168b830c322954459828d172212742f785370db60a2437682d313c604e436a844d01ae11d407c40bf88ea2e4423e802d014a116c07d83e908d2114427f810101f102ae5c188b30c3229542f786db03ce278413a86d6812f2e0c30c8a5511660a342f786db03ce1bb43ce890d13c61704445812502260b5a014cb651706186452a88b3051a09942b08b91093a0c541f8876906ba1b6c14386ed0206255c15a82d313c2278c4ed856d027200a4171844d011e141c09b818c810b2e445c38b8f010a2e540558b8717062e2c5c88b8f010a12745ca83b30b52158430c88b3054e084c2b982dd0f721eb43cd8139012e1db2055c2a70ae614ba04bcb910a9a137c2d6408597222e1c13d8b8f010a0ebc23e86eb17162e1c02a881706262e443078f511dd234c40d18e11030606546dd818b08c213bc5c18f3d1a860b0c15283d31f7e3fb4728876f06920bd405f8dd30542022c04b818f030e126c051843f0d2210142dc8f75014a02ac0fa8efc812f2e1c2b08b911a622e3c5c18b8b1e7a3ba40d18e11030606546dd818b08c213bc728876f06920bd47f683af0c1e191418b836503a63894002823a811738446988dbb03163864272808b012d00b62b085bf005902fe79e8ee91a62068c7088183032a36ec0c5846109de2e445c38b8f010a39443b7834905ea3fb45c5847d075e0c4c7a882c31f7e2da40068f75035a100c0e0803f03a6145c2cd8e25079e1a54002813100620384371822c813b126c2dc818f116618645c885a90ac212742aa8629040e2e240a68155013a0c240f882e2811702fc0b240859fda3cf47748d31034638440c181951b76062c23084ef1ca21dbc1a482f517062e2c15280ed1eea18645c88b8f0b522e1c2b0849d1a860b0c1e98fbf00aa183c18983af08fa00340fd81ad0386116c17b8efd007e074c28b8e25079e00140188f450e821a5409880e1043e03741d08fe5024e3f0c32184d7075a03d452e83f10ed21a5c36d808b12ae0b4c4c88993010a19d411882e7099d03d623e8d43087e029407a8de50176374a0d6cb87054a2e4424e8561171e183c1d7847d03f6003418980551fda3cf47748d31034638440c18195031611842778e510ede0d2417a85a91a860b0c7df80cb018a10140aa843f0dba374c71287690c8a1114002808b007e15e40188517035a) (q (ReplayFast.packedGroup 6 0x3260368b8b000600145c18047170e0d645c78b91172a159c40680c8801f2e54406867f0c322e1c00483590c7e10d42aa8407007a036c1558001027a0544350828305b62c8c58e8959080a003a064c7b9051d02a61ac83970591011e5c38038804b0b14011847d075e1bac2e2812901520b941f6810b096a17dc0238405030200940b782df028a04bc13b82cd019207cc285816a82570b140b9812b0c1e04d436f816682773f741c486cd0746078416781d50192138c2708418816f0bc405b820e82732c7c56487b282633f0c09d829901c23f3c0a5412d81521714263404d9226044c02681268213135c0844127972a1094142410b825216442a340578b220534170869f06aa015c0d281da81132e541ac855f01121aec5c784b30215044e5ca810b964a1b5a026c4b3009a1e52080c69f0629033e5c38591025205cc2a380b1071606bc1aa408989020d642af804a80072e1c3a58b8717060a7c5c78089170601b45c5829f171e39440018f51170e002469881a31ba606dc7088e1902163dd4189832f08c21dbc79e803f0b361a540748ee9044e0d2417a8515047a3fb46dd820908fa0ebc7e781250dd6389471781f700621b8c06781bf05e21d7c35e84cf04de135411c810082172e0c14f8b8f159a2e1c30c80f682033fb40af4089875e11f42b0804b011212c42b2404b85ee1aec06280cb0d3d000e5c1806d1716042c5c6811300962e1c13d8fbd0ac23f3c23e8101024e0a7c79e8e511a62068c6e981b7065e1e1c3b7803f1dd23bf43798e250b9e05cc7f68b8f075e0c4c5ca84951eea000c06087210b8205fc04440af970e22cc5ca855b01f215b42e086330635000e79e8d31034606dc19780e91dd2089c77e8b8d07a6143417a8b8f012a0f3c6a18b8b00da2e0c7088e191c5e022c77880311e8a050404b8fdd1fbe174434a8abb0a22000c1cf86c3015e135a080c04b1706042c5c6829f02022e3a025cb8300da2e545c5810b171a044c0468fed053e2e3c189847d1ca23dd47e78125024e00ce7128dbb1ba634c41048b831a8602447178b8d053e3cf40d18b87036e0cbc0748ee9044e3bf41e9850d05ea2e3c3c3876f007e025401980311e8a025c34a823d0096000a093c06d172a2d145c58817159a2e0c45986190d4e233403481b9010a05dc2c7890f06ba13b415d4125970e158417080a90b220fbc31c814d0b8a10fc34f827704fa1792089c271170d042e5c3874b17062e2c5c38039171e2b3430c80f68213025c04a8695047a000a060c749102e12545c388b30c3218fc2b680c1056e079401d81d5032e1b1a082cb95102e156c33f840a82032e1c0b9856105c218e430281a70342158c12283f1095e1a7c202814681f700e45c783590ac20b240c386dc81f32e5440b855b007903de240835905ee0314065869f079a0edc07186ff09e502360c8808c806738446a18dd300662e1a07acacd120e0e62072cc6b0819038e1db84a681b300ac5c18e2f05221b9a069c695047a033e3238158803b350c00e825e818f024411f40c39726191406383590ace126c3d6874309ed02fe0a980be81572e0c5c780ab0cde295406c40bf8216038c0bb40bb8ada065c0b440a7970622bc5c780ab0cde29543c48b2b011e18f407281d6811b12543d4406d878616dc5c984ad01762e0c03680a70b6e2e4c1e1858d011902ee2378b9081572e3c52a80f6811b2e3c337808c814f0f0c1758b92814b3d4418985d6813b38ec71e83e307a2219c2c4409786261d0204ac3130a2d02365c78297018502262a3808902f5022e6a18e111a622e0c13984e5027e1b9a042cb830df2033a03ecb83053e13345c6406d80562e0c5c5806d171e0a7c5c68b9300722e1a039c0e50f7501b65c984ad0639012e26b826f01761e5c024ce111b7638940f78b890dee195a015cb91005612745c9402b970e00140f68b90804f34c40364005854a2e1c5c88005004e09ec5c58b95093e17ec5c78073057a2e4c2b0812d0892063c124402797222e1c13d82a5171600140138b8314aa2e445c3807317260b6415e849d0ac20fc437881c8804f2e445c3827b004d00a63628b88804f009c5c88b8717262e3c1d7802902420b02014cb8317260d941b183591e7a3ba469881a31c22060c0ca8dbb031611842778b8b1ca21dbc1a482f51ba608247f68e191c4a38bc135823a804f2e445c3800517162e0c5c98561093a22cc30c8b8f010e0c543dc81c90f36233409c8b89029a063c2d4860f0b8a10fc1b082ff0092012c12981ab0d6100165c98375170e2e4413d8004801b0d843d84005854a0f4c5c58085170e00e477e8ee91a62068c7088183032a36ec0c5846109de14345c18d4317220b0c7df8fed0052015440b8005011600145c58b870052015440b8f511fda0a941e9808500723bf47748d31034638440c181951b76062c23084ef0a1a003479d82f51706186452a88b3051a15845c8849d1a860b0c7df85ef0db60a2448686fd0ada13d47ba81e705a209d41cf80a700fa0df47e785dd0b8e194415785150056009c01f859b02b9022e0cd80790aaa39447ba80d70ede374c03e86f304123f3c0b0806d84521a2c0454005854a2e2c042802908fa2e1c02a8f511fda0f4c01c8efd1dd234c40d18e11030606546dd818b08c213bc286800d1e760bd42b08b91093a0b0c7df8b691eea) (ReplayFast.packedGroup 6 0x3fb47e78017005a11f42b083d31a62068c70881831dd239441138efd0a1a3dd47a8802b17060a7c5c78f3d075e0c4c375802305ea14541898f51034606546e9813b036e0574230822a804b3fb47e7804b002e11f41e98d31034638440c18ee91ca2089c77e850d1eea3d440ca802b00062e0c6dd829f03162e3c79e8e1908c20ebc18986eb05ea1dbc28a803f0b36020471280250412374a012ce2f0d2a08f47a8826b00621b8c069815f016e09bc012404b9716000c5c18b8706b211e43878455009e032c34f8551007217bc30c80f7171d00967a8824c802f0134001804b171a2e0c5c38b8b040e00ac012821104262e4c5268017014610fc01c8a3f00c22e3a026c04b171a2e4c5c38b8b004a00ac00185f1171217141018201029a0ca402d816680972e1c5c18b8b004a03b45ca8b93095a000c1098211127615845c186b3149a005c2b981730936021c45980fe804b2e4c0258b8d00562e0c0268b870ac20094256804b171a000c2b98213171600ac5c183b901aa1aec2a88755000217bc30c88b305a218d43b1873f0b821cc452e82bb090a0e54039404d971e0a7a025c02500062e1c1088b8b00562e0c025803905162e3a025c619159a0a7c07b8b8e804b2e4c01240338402042c02b402580da2e3469881a31c2239445c58b871ba606dc5c1802b00d600cc0b98561009a2e3c2e78e19172a125456680af019e3fb413d8b651c4a3ef47178025168a2e0c03e835d00d100966a1808b00960d747e78f3d00da00c47a28e511a62068c708819517162e1c6e981b708c21dbc01f8b8f0066173c5c683d31dfa060c77482270a1a1bcc3d1806b170600ac5ca81391eea009412d826f0e9a1a3c04e854303d5012e23e804a806701b45c68b8b005601ac5ca800317262d14042835d06ca0d8c1b080691f9e00ca042cb8b00da2e1c5c18b95171a01ac015829f171e01f47e7803280d32b345c188b30c32000c10386a7119a01a4042811d0b1d00ce7288b83005601ac0368b8d053e2e3c0018fed17263dd41898033010308040ab407d9726158446685f9039210cc36e84af080a11f417b406d80da2e1c5c9805d039500565c9801501f501b65c38b8b00da2e3c5c9803880db2e1c5c1802b0c322b3407b8b9280af2e4c0b985770716015c058406b80aa2e1a031cb9501ca105a030cb9301c60b4c2c0400380062e4a007c69501a608f4161800e804b3cf41898108801f3ef40984003970601b45ca800317162e1c012800901da2e3440680790d662da403086491712003a030cb9500122da416580a1016a0fe42b6402580fa2e0c5c38b8b000601b45ca8061102e01e4015856116d2018c0358b8d07a63bf47748d3103462e1c6e981b7065e03a4708846109de143403e800300c239443b786f30f4600ac5c5806d0be200b400f847d1ea22e0c5ca881700f238642b08fcf16d20c4c1d78023004a1bac28a813b1c4a04ac7de8fed01023bc40188311044a1494070811b01ba0e847f2856f014a3d1479e829e80c72e3c19e8063122619941f8839b0bd1020672880d880d72e0c5c3800300562b34035407d80562e2c036800300c22e0c5ca81390d66293403e861911660a7456680f50ce62e3c040800300562b345c1806b170d02065c6893b006e040c1b580ff021e0ad43a28119024a15b424880eb0fe60acc24b406b80ba0cb42b0835903961eac49d838680c309c45c340058b46355a001cb87000a000c13d8b90808334c45c180910ec2350c05e8220800b000c0028b8b170e036c5c18d310346374c0db832f01d203145c683d31dfa3ba40208fed00c21aac449806b1ca207a4113876f0a1a1bcc3d1812f170e2e2c03080411126036c31c80c9170e05341728b831716018435380d700062e4424e8b8f075e04b423d83a70d0e0204352412f8c363f3c77480c51dfa1bcc778803117062e2c35586a70ac2000c5c8849d058600140048b8d00da2e544068fbf02522954595866f048202e413a80a70ed21eb40c3835d029104a61808b8f06260502064cb8317161aac2b0800317221274002800900da2e544068b2b0cde090405c8275014e1eb41b1815480c3036c69881a3170e374c0db832f000600145c58009018a01b45ca8b830c7e15f479e80c90f0e01ac0948061007d04a6001800501b62e2c5c38009170601b45ca863f00d615f479e80c5171a0f4c77e8ee91a62068c6e981b7065e03a4064878709de143417a8b8f1fda2e441618fbf1eea394430d80311e8a3f3c12d406b80da2e54001800517162e1c00480db168a374c6988dbb0412068c0db80c5171a20345c88b8301221d846a186cb017a16ac466868900d5032600180050afa04945c7406b83920322020c00317220b0c036800517162e1c00480db1ba634c46dd82091706068c0db832f01d203145c683d31dfa3efc7ba8ee901322e3c79e81290d4e350c0488fcf03d213bc28682f51fda04bc5c18b8b00062e1c09486a701ae15845c8849d0bba04b4020865d00d61a1a097c061007e096c7a280310c363942094cb8b00da000c00280db170e00245c88b95170618640628b8d101a18fc2aa803d0ed2272c49c8733027a1a840818655131e0344232826881b709c45c340c9915e18643b4876502d20b1c4288119109903165c3806d1716000c0238b8f17222e5406481c10c8a031406581870cf9)))) (q (q (ReplayFast.packedGroup 6 0x6dc1978e1108c239443b78039038e05d40098d43002a36ec1048027000a3bf43928fed1ea23f3c00c801b07ae007477981bd06220c040888007170e00045c18467075e0c1423d85550c96000a003cf3b001e002c0038fbd1c4a0c1c09086390105007e0228b951376190417780b3107a018a00acb930ac203ba008c001172a2e2c5c78017002a2e1c02a8817170611f423383af0dd60c2c5c9856108f60d3c2aa83050c96000c0b780110962041a001cb8700a2000c31b8404802f2da40e88b92802b2e545c3805517061362009cb95102e10f419980450ad900465c3814300f60a4a005cf5106223d1400b800f1eae174420a40079ea23d140038f570436190a002cb8d1dfa0772001c02f170d00065c98013170e15845c18001000a0044001849d0e86002c1b1836506c1004e5c1801117162e4400180150009002e21c8755008500060028003040a2e0c00f8b8b172a00444578b8700022e3c19880ab13662e44355821704f6241401240019706002c30c8b93170e15840098b8d1716001400888af000600545c8849d00020d7401683170d56198c03a818f091a0914011400197262e0c00180111716001400a8b91093a2e1c2b080010f5a0d941b1836080032e4c5c1800300222e2c002800b002a2e4424e8b870ac22e0c5c580110eca18645c98005115e004c5c68003046a08cc10182010a8e0c5c3dc8551031e10fc1228001061209b42e081e707e500565c98b870ac222bc0bc8203040218e42a3810080172e1c001800500662e4a002cee900222e241f38d3103463894005801f171600a45c38dd3036e0cbc3c384ef00060014121834910a22e0c0098b931fda00541988b91171e19bc4578207019a36ec14e87430baa08247ba81f904ae0162016c35d055a15442f7876480532e0c0098b8b003e00145c98fed002200541988b9117122e3c212866f07ce34c40d18e250016000c7748b871ba603340db8e511b76090c113829d033e08241a48f751a86024430d80590d2600962b680a6802b2e4c00a402394ba01fa00ac005095a00541d985b7035100565c1801f1716004c5c68003000a15fc0088b89170e158400a8693004617040128b8704f60052012c7650ae61eb2011c5610afe22bc103863f019a15b410e803b01761d942b98086802b2e0c001801100262e345c58b89000a007c5c88b87011a15fc2b98576800b2e2400f8b8300222e2c0018207172a00145c7833114aa19bc1208789084a2cac5c88b930a3e12cc31e8117022a010c11a822f08d900160098b8d07a63bf4774801117120f9c69881a31c4a002c5c38dd3036e0cbc3c384ef0a1a007c5ca8b8b17062e4c0118dbb011a08245c88fbf1ca21dbc37987a3004a1a9c7f68d430122186c7788031060200544458004802b2e2400f8b8b0022026479e8014804b004c5c683d31dfa3ba40088b8907ce34c40d18e2500162e1c6e981b7065e1e1c277850d1ca21dbc37987a317062e2c5ca801f1726008c0468fbf172236ec10480ed1eea15f40688fed1e7a00fc04a83cf002a2d7c012861b00623d1404b869502b50016008801f17122e545a28003040e039c5c58b8300262e340468fbf172236ec1618fcf00260044698820917062e2c3538d430122186c0188ee91de20c0400f8b891fda035c5c68b9501da3dd471288af04b63d1c1d7847d025209bc08680f30cde023c595862d075202e400240259712007c5c580110006081c6988b830ec202440208de51bce350c0c48093119a215401440159ca22e0c00f8b8b00262e345ca80ed1eea2e240088d3109b200546a180c680472e1c01180cd1721008e5c1801117162e1c5ca8013171a2e4c30c8b89003e000c103810500462e541d78b2701da2e245a286ab0d5e224c390847b111615141ae8a5d01ce10b433585e2804715844578b87172605e4060401f971600440048b868027004c5c98b8b008d005e7a881628027004c5c940159f9e0b0c0e24013970e2e3c00a8017003e004c054401f971e005400b8b83149a2e2c09984a50c3200444578003040e0d645c385670186026c3d68a3f017d005e00b8b91002a2e0c00887a109360cea00bc493002b005c00a8b9106b22e3c00184a105aa01d41644017802a2e445ca80110006081c5c18b8b16d212dc5c3849b0c8900561ac8b950022000c1038b83002a2e2c5b480170f6a157c3aa84b6802f00440048b86802b2e1c00b8b8b1706004400a8089001100560048b95011a005200bcb8300222e245c588af02f21922008cb9306ea00ac011801117062e3414f4011972600445c38b8b004a2da45c186b30006081c03c802b0ac2007c00b80f50079005e0118b87002e01540088b8d12762e2c5b48b830d66293423e8b8f005604e4001820713a6290c53086830c320ad432582b30746176c03140259706008c5c380110006081c03c8b69005604e43598b8d127629341b5861911660a7456680f500ce192c33980ff006e043c2b681190e8a03ac24881370fea015430282fb092d008e5c98b8317162e1c0088003040e01e42b38b690d6601742438a4d0056186445980f50c9600f42ba84850d9e05f44e986f100e20d7c02980351276019c4b48a4280232e4c008874b170d004623e8b8700062e0c01182130ae612b406a84ed0aa2004403285ef05a61b42011c04b170e009413d8fbd02e6) (ReplayFast.packedGroup 4 0x142e0818501be076408f8176801f1d245c38561172a203412086d3171205b42e38639029a080c34f84f9159a01bc03b400d80022e4c006834f024500365c98b8317162e54406800300022da43da834f172612dc5c385610ea9002e5c9849d03d900265c9849b0ada02b438281b2800f2e544e58a8305f100163a487550a02187c3104003972a00045c38b8b00062da45c98561069e002c0c781870d82073419584af05fa1cc41b884388007374c6988001170e2e2c0048055002200ac5ca8b8303c600546dd8209034606dc1978e1108c2205c5c98e510ede071c7f680451ea23f3c45980130072350c77e8175004e1c94002801f1eea000c0038f3b0536044400c8d3103462e1c6e981b7065e2e2c0048e1108c200ac5ca8055102e00445c1800103c62e4c728876f0072071c0ba80131a8600546dd8209004e00147a88efd0e4a22cc00f80071e760a6c08880031eea3fb47e780210b9a1a2c04f859b001e190c7ab8f45037a01242e2814d05c218e41f7800c803300647de805f0f4e0dcc0a7840880330f3c7a880010d9a1494070811b01ba0e847f2856f0d2a098c07e400b97260d3c2b080b1077e085425786c1080a0d441bb81fe800f0744000400397062e1c5c58009005601545ca8817002200045c988b3003e3dd469881a31ba6)) (q (ReplayFast.packedGroup 3 0x1584002802b00062e3c59289b30d72002c5a281270226109400386af0c161ddc2598611010e0b44376825502ee2a3c158400b80aa2e1a004cb95000a00ac0048b8f164a000c5c589b30d4201545c34009972600240028b8700562e2c0018b8300aa2e5440b85eb0ab6272c2b68409107606d2004c00500062e545c5802b171217ac000834f08ce0f1c4e58b8308ba03e2002c001170e002c5c88b95171620345c188af001a2e3c595866f00022e4c1a78b8709561d24125800313661ae42b0800500022e1c5c985611716000c5ca8b8309361d543bb8009077e12bc093817d02ce18e45c44005801e12cc5418a850a02) (q (ReplayFast.packedGroup 1 0x12b400285b7048e09640d4862916d20d3c11b873108720dc42a7400580aa2e1a001cb8b001200045ca801717062e2c0008b9517260d3c5c384ab1166) (ReplayFast.packedGroup 0 0x2e1c5c18b930002000c0788b8b1166063c24d85610b92))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000002000000060000000000004000080088000000420000090000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000002000000060000000000004000080088000000420000090000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000002000000060000000000004000080088000000420000090000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 31, 53, 58, 87, 91, 103, 122, 173, 174, 205, 230, 234] 0x44000002000000060000000000004000080088000000420000090000000 hsat ?_ (by rfl)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j4.mp hpred)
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

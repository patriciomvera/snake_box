import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be35c6785f)) (.fork (leaf 0x1021c437869) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1b235c2c857)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1422644a889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xd8daa248)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1d239454869)) (.fork (leaf 0x11e23445883) (leaf 0x125643274))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xb956b236)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16629c51883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf25dd256)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13683c))) (.fork (.fork (leaf 0x102145) (leaf 0x1da394668c5)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be27c4d897) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x128820)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16224447889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x120890)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22a452889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xffdf825e)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 11 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e6394718a3)) (.fork (leaf 0xee1cc33837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3545a895)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13a26c4681d) (leaf 0x144681286))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xdfdb824c)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2744680d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x11e88c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x2402803004003004)) (.fork (leaf 0x15e2a4538a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12e8ac)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x105147) (leaf 0xb155b2b4)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x2023e46c8b9)) (.fork (leaf 0x14227c4e899) (leaf 0x1478de))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xeadce252)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd159b244)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1762bc5588b) (leaf 0x151872))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x105603262)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61cc31833) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2c45782f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63cc59873)) (.fork (leaf 0x13e2744d88b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdc5b1360)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1de3ac7186b)) (.fork (leaf 0x19a2444688b) (leaf 0x13b846))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x11d80a)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x5702e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x12d82a)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee39c63867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13783e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe75c738c)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23bc758af)) (.fork (leaf 0x340580a012223846010) (leaf 0x13666527e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xcd593242)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xda19416825)) (.fork (leaf 0x15e2b45582b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x102dfe260)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 8 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e63ac71863)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de39c578a7)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144858))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe25bd24e)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x11f88e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x12222408809)) (.fork (leaf 0x1161a7) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xfcdf23e2)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e23a4738a9)) (.fork (leaf 0x18624c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb5563234)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1822844e891) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xee5d53a8)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd55a3246)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xde19c27847)) (.fork (leaf 0x15a2ac5282d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x108e0a264)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 21 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x116a2b)) (.fork (leaf 0x1e61d439833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023c440871)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1b22844c889) (leaf 0x142854))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdb5af24a)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63b4758ab)) (.fork (leaf 0x15626c45883) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbc5712e0)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xde19c31847) (leaf 0xf45e1258)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1a233c668cb)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe65c5388)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da394668ad)) (.fork (leaf 0x1a224446889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcb58f240)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1308b0)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 7 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e639c718c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe0dba24c)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19e2444788b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xc3d802fe)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x11620c05803)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xfbdf025c)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d239c728c9)) (.fork (leaf 0x12622c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb355f2bc)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x14227c4e821) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xecdd2254)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x123816)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x106e06262)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 21 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 0 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21dc39857) (leaf 0x1348b8))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17627c4d893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12681c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f63ac658ab)) (.fork (leaf 0x15a2744888d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc05792f0)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x72064)) (.fork (leaf 0x16a2b452825) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf85e925a)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021f43d875) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1de3ac738e3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1161f7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1298a2)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1de3ac738cf)) (.fork (leaf 0x16a2644a893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xcf597242)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xee19c1b827)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1508f0))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x103e00260)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e434839) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f63ac5d8ab)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227c4b81f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe35bf37c)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e27c4780f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc758730c)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1722a453889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xfedf625e)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23a473869)) (.fork (leaf 0x19224444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11b806)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x2023f4768dd)) (.fork (leaf 0x1c22844e821) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd219422825) (leaf 0xf05d9256)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1f63d479873)) (.fork (leaf 0x13225c4a889) (leaf 0x141852))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x124818)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xf61ac2d84b)) (.fork (leaf 0x15a2944682d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x109e0c416)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 18 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1021c428831) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd219c32863)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b22644a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xd9dac248)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13623c45883) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xba56d236)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x12c8a8)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1ec3583b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1be35c678c7)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x1458da))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe5dc4250)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e23b4668ad)) (.fork (leaf 0x14224446889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xca58d240)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1005f93f0)) (leaf 0x1ee35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 7 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc33857) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x14227c4e89b)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ba2744a81d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x10c15d) (leaf 0xe05b924c)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x13e2444788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xc357f23c)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xfb5ef25c)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3783f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb255d2b8)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1822844f89d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12a824)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1aa2744c895) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd259d338)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d62bc5588b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x105e04406)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 21 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21d439865) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e638c59873)) (.fork (leaf 0x1762744d893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdcdb2362)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d638c6586b)) (.fork (leaf 0x19a2744688b) (leaf 0x128649276))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x6a054)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14b866))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf75e725a)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ce31c53867)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1d239c728e3)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x112a23)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1468dc))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe7dc838e)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1a626c49883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xce595242)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1035ff260)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 8 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1da39452865)) (.fork (leaf 0x1021e43a869) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac568ab)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17e2844f897) (leaf 0x148689288))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe2dbe37a)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc6d8623e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x15222414809)) (.fork (leaf 0x15229c52889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12f8ae)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13224444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb6565234)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x14227448821) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x12b826)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x13be70280))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xd5da4346)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xba16c2684b)) (.fork (leaf 0x1622b45288d) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x10960b414)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61dc39833) (leaf 0x10d613424))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023f44087d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63cc698b3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdbdb035e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1da3ac6586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x126e46274))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbd5732e4)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x4f01e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xf55e3258)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ee3bc73867)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1de3ac678cb)) (leaf 0x1121b1))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe6dc638a)) (leaf 0x1da3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1a228448889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x121812)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1422741081d)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1025fd260)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(bitC h 23 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da394568a5)) (.fork (leaf 0x1822c4578a9) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x146685286))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12781e)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19e27c4888f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc4d82302)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x14620c11803)) (.fork (leaf 0x1111a7) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xfc5f13e0)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d239c72869)) (.fork (leaf 0x18622c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb4561234)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1c22844e899) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xeddd4254)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd45a1246)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x20230440841)) (.fork (leaf 0x1622b4558a5) (leaf 0x1528f4))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x10760740c)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 21 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d6394718a3)) (.fork (leaf 0xfe1dc39857) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17a2d44e895)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x13a26c4a88d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdf5b724c)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x19a2b44888d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xc157b2f4)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2102202402803004)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf95eb25a)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021f42e83d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1f63cc758e3)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe9dcc252)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1de3ac7386f)) (.fork (leaf 0x16a2744a893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x122894)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc558a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x131832)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc5d8b3)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be2844f88f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe45c124e)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x12223c46889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc8589310)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xff5f725e)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1d239c54869)) (.fork (leaf 0x19226444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb8569236)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x15629451883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf15db256)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722644b889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd7da8248)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xbe16c2b853)) (.fork (leaf 0x1da2f45682d) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x10a60d418)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 25 6 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021c437831) (leaf 0x1338b6))) (.fork (.fork (leaf 0x10213d) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722644a889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xd95ab248)) (leaf 0x1181c7)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f63bc768eb)) (.fork (leaf 0x19623445883) (leaf 0x125643484))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xb9d6c236)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1662ac51883) (leaf 0x14a864))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12c828)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x105145) (leaf 0x1ea3946a8c5)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1288a0)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a224447889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xc9d8c240)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x13a2540e815)) (.fork (leaf 0x1722c454889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0xffdf83ee)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 11 6 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e63ac738e3)) (.fork (leaf 0xee1cc2b837) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ba2844e895) (leaf 0x144e82286))) (.fork (.fork (leaf 0x10615d) (leaf 0xdfdb836e)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2b44680d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x640a813024043084)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xfadee25c)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021fc3785f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb1d5c2b6)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4e891) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xeb5cf252)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de3ac678af)) (.fork (leaf 0x16a2744c895) (leaf 0x140850))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xd1d9c244)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62ec578ab) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x105e04262)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 21 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615266))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15e2ac5388f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdcdb224a)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f63bc758ab)) (.fork (leaf 0x15a2744688b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11d88a)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x5a034)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x12d8aa)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1378be))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1101f7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14685c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe7dc8250)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16626c49883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xcdd94242)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x15a29416825)) (.fork (leaf 0x1762b4558a3) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x102dfe3fa)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 8 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ca38c52865)) (.fork (leaf 0x106a0b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1622bc568ab)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe2dbe24e)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc658523e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1322240c809)) (.fork (leaf 0x1171a7) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x12f82e)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e23a473869)) (.fork (leaf 0x18628c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb5d64234)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1c22844e891) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xeedd63aa)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x114a27)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd5da4246)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xee19c2b847)) (.fork (leaf 0x17a2b45582d) (leaf 0x153876))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x10960b264)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 17 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61dc39863) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023e440879)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b22e44c889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdbdb024a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f63b47586b)) (.fork (leaf 0x19626c45883) (leaf 0x126645488))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbcd722e2)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x87)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xf4de2258)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3a473867)) (.fork (leaf 0xf61cc3583b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3ac668cb)) (leaf 0x3603c0600b11582a048030))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe6dc6250)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16228448889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcbd9031e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xee15c1b817)) (.fork (leaf 0x1762bc568ab) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x101dfc260)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 7 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e639c718a3)) (.fork (leaf 0xee19c2b837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x10210418821) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1622bc56831) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe0dba372)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15e27c4888f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xc4581300)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x12620c09803)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xfbdf03de)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d239c728a9)) (.fork (leaf 0x14622c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xb212422809) (leaf 0x11a804)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1822844f899) (leaf 0x148860))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xed5d3254)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1de39c678af)) (.fork (leaf 0x16a2744a815) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x123896)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1d62ec5588b) (leaf 0x152874))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x107607262)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 21 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d6394718c3)) (.fork (leaf 0xf21dc33857) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdedb624c)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63ac6586b)) (.fork (leaf 0x19a2744888d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc0d7a2f2)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x73066)) (.fork (leaf 0x1ca2d452825) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xf8dea25a)) (leaf 0x1ba35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021f43a85d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee3cc738e3)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1181f7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe95cb252)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1de3ac738af)) (.fork (leaf 0x1aa2644a893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x122814)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x620bc1682b)) (.fork (leaf 0x1d62b45588b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x103e003fe)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021e42c839) (leaf 0x114e22442))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e2844f88f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe3dc037e)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc7d8830e)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d22a453889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xfedf63ea)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1d239c64869)) (.fork (leaf 0x15226444809) (leaf 0x13a844))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb7d68236)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14e29451883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf0dda256)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422644b889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x124898)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2b45282d) (leaf 0x154878))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x10a60d264)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 22 4 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xda1ac32863)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1722844c889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12581a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63b4758cb)) (.fork (leaf 0x15623c45883) (leaf 0x125e44486))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbbd702de)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x85)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xf3de0258)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11762726c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de39c678c7)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe65c5250)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16224446889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcad8e240)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x130830)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d639c718a3)) (.fork (leaf 0xfe1dc33837) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1622bc56891) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145683286))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe05b9370)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15e2444788b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xc357f2fc)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c868))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xfb5ef3dc)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb2d5e2ba)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12a8a4)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd2d9e33a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x106605262)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 21 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 0 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1d439865) (leaf 0x134838))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e634c59873)) (.fork (leaf 0x1762744d88b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdd5b324a)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d638c5586b)) (.fork (leaf 0x19a2b44688b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xbfd782ee)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x6d05a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf7de825a)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x102a03) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1da3ac728e3)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1141f7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x129822)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xced96242)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xde19c17827)) (.fork (leaf 0x1762b45588b) (leaf 0x150870))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1035ff3fc)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ca31452865)) (.fork (leaf 0x1021e43a839) (leaf 0x114621440))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1de3ac578ab)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1be2844f897) (leaf 0x148689510))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe35bf24e)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc758723e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x19222424809)) (.fork (leaf 0x1622a453889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xfe5f525e)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x15224444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb6d66234)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x110a1f)) (.fork (leaf 0x1822844e821) (leaf 0x149862))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x12b8a6)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ee3d479873)) (.fork (leaf 0x117197) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd65a5348)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbe16c2784b)) (.fork (leaf 0x1da2c45682d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x109e0c264)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61cc31853) (leaf 0x10de14266))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc558a7) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e2744d893) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdc5b124a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3ac5586b)) (.fork (leaf 0x13a2444688b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbdd742e6)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x5602c)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xf5de4258)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1f61ec3985b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1b235c6a8d3)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe75c7250)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1a22c448889) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x121892)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x14227c1081f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x1025fd3f8)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ea3945a8a5)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x12789e)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x11f80e)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x18620c21803)) (.fork (leaf 0x1131a7) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xfcdf225c)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x14624c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb4d62234)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1422744c821) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xee5d5254)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2644b893) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xd4da2246)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbe15c27847)) (.fork (leaf 0x15a2ac5288d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x132834)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 17 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e6394718c3)) (.fork (leaf 0xee1cc33857) (leaf 0x110619430))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ba2744d895) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdf5b736c)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d632c5586b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13c848))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11e80c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x610a212422843084)) (.fork (leaf 0x10f1a5) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12e82c)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x138840))) (.fork (.fork (leaf 0x101147) (leaf 0xb0d5a2b2)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14785e))) (.fork (.fork (leaf 0xe619431823) (leaf 0xea5cd252)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xd0d9a244)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1318b2)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x115623444))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ba354668c5)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xe45c1380)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14224447889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x120810)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722a452889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xff5f73ec)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1d239464869)) (.fork (leaf 0x1922a444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb613425843) (leaf 0xb8d6a236)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023fc7b8df)) (.fork (leaf 0x15629c51883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf1ddc256)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1b22644b889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xd85a9248)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xf61cc2d853)) (.fork (leaf 0x1da2b44682d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x10ae0e264)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 22 5 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 11 4 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe6c4f9839c8a8b114422a88bf0b9e238c2a1c71d1149150610a81ee84fb263c35185d904f914f64cb84730616144c3fc85288a731c6c29bc6dd0eb109f64c7849f117e180a13bc27d04ee0e2a292c10707da05b2290c3e50caa162c2c2450d820e0e52285c6551266246a284c8eb11da05c2283c67309fd141635286ab134d140e3b88a470ee91406414882b071d13fe3c0877b07a113e63e684f889fb0b2c166838a89f70d243d484f98fa20f42276c089036513ae2d3882b0b09136e06880d3072513563c5878f071d0d264ca87a506921ea2269ce1d1c5911be2378c7889a311bc63b44cf88de31d2266c46f18e5132e2378c70883310645c744c988322e32263c4191715131620c8b88898710645c3443b88762e02260c43b16fd12fe21d8b7c897b10ec5bd44bb88762de222cc45916c512d622c8b60895711645af44a988b22d72253c45916b512960058b5288cb1194581449188ca2c02247c46515fd122e2328afc887310e4571445b88b62b4a244c45b15a1117622e8ac4886b11745614427956a109c21a8aa6890f109c551448593161bfa241c9870b3909764c4825c81ef261407b431b8636265a240c99b129a11fe37d885688fb2634047847b867a031223cc795132e0ccc183447785860e2a23ac6230b221822239c0c7131911c664886fd192511be636800118dd11b65b2859916cd00a64c680c500520322235c82d105e0e3a234cadb15ba1186275899288b32d5c1f28b5888772dd45bb8108886f2d944e98b6688672e445c9813888332e0c2008b84882b2d0c5a089cd1631002e583800b08c6119459e841515e62c0c589800b08ca10e459e8415167e2c945938b19161e2c042348af0882b2cbc5968ae913922baa005c46b08da1194582846315ee1184573845b15b2116420c8433086e10ec20a800b1c5638a4534400b801629da20ac415150910ee21d8a8e886f10dc54e443388662ab220cc4191579116622c8aca88db2c1c58b446b88ca118c21c8b2916562c645838b1316062bd4234cae315b6270c56e4427884e2a441e98a92884f109c54a446595f20fdc57d446388721184572443988c6119421c8435084e2adc55c8ab1154a2a9c5508a95044e2a4a232c45d158d118e22d8ad488c3118422e84591591118622d8ad688bb2afc0018ac088b72b341f08ace88b3106421c8aba883310cc20c8aaa886710dc2198a9a886f10ec21b8a8c887710ec22c8e291c4e299a22cc00b14e910ee20a8a828873106421a8aa8883310cc20c8a98886710dc2198a8a886f10dc21c8e271c4a299221cc00b14e510de20a8a80886b10642138a96883310cc20c8a88886710cc21a8e251c46298a21ac00b14e110ce20a8a7e884f106454384270866388470f8a5e8867002c5364427882a29ea20cc419084e388c7108a60884f002c537441994fa10564c48a788017261453540098012283c005440d8012283400544078012282c00544058012282400544038012280c0054007801227b40054005800a26dc0034401800a26d400343f7800a26cc0034003800a26c40034001800226bc00143e5800226b400143e1800226ac00143d3800226a400143d19316261c4d14393931226144d0438f930e262c4cf438b930a26244ce438792fe002a1c1c96100150dde4af800a86eb257400543718e2e001a1b7c715000d0d76389800686971c4400343498e1e001a1a3c70d000d0d16385800686871c2400343358e0e001a194c705000d0c8e36880028623171c00342ff8b8a001a16cc5c3000d0b462e08006858f16fc00342bd8b7a001a15dc5bb000d0ade2c18002856b15fc00142ab8afa000a154c57b00050a9e285800684eb142400342738a0e001a138c505000d09be281800684db1404003426b89fe001a134c4fd000d099e27d800684cb134c0014263899e001a130c4cd000d09662658006848f13240034243898e001a120c4c5000d08fe2618006847b13040034237897e001a119c4bd000d08c62458002845f1224001422b890e000a114c4850005089e2408002844b001c23f80048447001c23e80048423001c23d8004840b001c23c80048407001c23b80048403000c239800083c7000c238800083bf000c237800083af000c23680008363000c23580008353000c2348000834b118c004416b88c200220b4c45d0011052621c8008828b10dc0044143886a00220a0c405001104b62018008822f1004004411586960022089c349001104461a38008821f0d14004410d84e60012085c271000903ae137800481d309ac00240e784d20012072c2670009038e1328004815f08cc00040a584620002051c22f000102861158008813f089c004409d822e001204dc115000902660888004812f043c0024095821a0012049c0eb000101fe074800080f7029400240778146001203ac0a1000901c604f800480df0274002406d81360012035c099000901a604b800480cf0254002406581260012031c0770001018603a800080bf01c4002405d80de001202dc06b0009010603480048057019c002402980ca0012013c0630009009601480008047009400040218046000200fc02100010076002801d000d006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x369c1da8da88d67206445c88a68d5b1444249848c8d4b1e4c26f84d68d332024380468b8a1e14441c746838e3a22dc45346818c661db233cc4e507c21e4c277860e8cef264c4998668875b369c1d68da88ce70d0c1948671932a196c52887aa8ccb266441f8a431081198632586750b51196e3d189948c9b19944c9464b8cf219f427f4649810e0e4a322cd311a661f944ca4643923229444904477857e11da320c8a3146e22aa31fc2e101ca0b9a31ec257072918ee40d881d071d1816302898e859f0b3c4cb46378ac60f42185c99708a20c2a18dc319063614ba31ac105036518ce3938729071d18a61d383a90725155e1b6836b0715154e403898c84cf26342ab82670aa518960f381f113d61a52310c7a51329187e41d89988c3b369c4368da88c371f843f383d08c3326641d480f306fd184e4cd824d074e17de1cf89d7073117d607f81c70369179e12682f705c5073660b81cd183117362bb8579134d0fae26f852880b737cc2188df4806737ac6f68935132900c61f58032805f27540b94021805e00c402d8021003e17344c745c391b2170a2e6c20d0b9916064138825071d086627f875a80832f345f140358aca159c169403384ae0aca017c01f004600bc01a8031131e08640208033019616042be859d132613a44ca40cb819626322e5c7ad13291726139826f0a4d0ede1db89a48b8f05dc4eb81708b8b216c523885e8b7f16a43ad45bb8ba616342c245b99bae10146ec458793ce079a29fc98d041e033210cc219132613a44ca4219805e00c44c7857d003e01040198219006a008c2ce85f713fa265a29ec20d0b6114e66d38da910f621f41e84219931a086c06640c3819a2632060c3d10dc61eb2019c0c1006200d410c80c3131e00cc001802307a622fc2c089950ba2263c27284df0a721b8c29e83d1071e188c2e486068a7b1744272853c818f26344e280c68a7b137c29c86e3071e161c1e840c1804600bc01a8031131e030c2c085b9003e008c010802f006a0104018898f018614f4060853e8b7326342ce86a9132516d66838d1a8abb173c471871d0bc115666b584031ad914fe00f8023004200bc01a80410062263c061853d138a2632291cdf70b7114264c68215018d0fd64cb82c1060d0f8e3ad877b0b5a157210cc219003e008402d8031131e0f8c2e2821887c708342da421987a6000c00f8023004200bc01a805b008200cc01880c30a46263c29f82190a7a08640bb817113ae266c4c785090b7e0f8c1fa453f803e008c010803500b6010401980310186148c4c788bf0b020f4c4ca85390b8e16fa1fac8bf104616ea1f1c21902e20f8c1f885e702ee275c4cd8509021216044c786a30ab209b429f853b0abe1bcc1e885cb0b02156429f85d307ea26522e5c8bf0579171e351851312e217642e086948b7f08340bb81ad03c90fd62ac8565133617fc26f83f50a720e3a291c98d042a031a061c0310bea201c29180c30b96263a203c4071c0116e62038dfe87eb266c46588c50fe2137c2ac85010ace16fc1fa457b90ce21944d345238bea201c0618031131e016c010801f0b8a08342e340c38062263c45f80c28a4317242d3852085a725244a289a681870b4c2dc85f5006200cc01a800307a6263c2bd80910186148a2bdc57d132616442bd45598d46144c29545238a46263c2e8857d132615ec26e84e30b160f4436b838e8a47147c2918559142e156a169c01f0042016c01882d3131e22fc38e820d0c25185e4c786a30c2d184e0bb817111ca275c4cd8823115625c40d681e485a70b4c10643f593361a8c28985ff0a5609b42b2856707a2269c379894510ea2182169c01f00460b4c02d8031004200bc01a85f50b7200cc0bb817107da0fd430c85f7131e1a8c289852b04da22fc4c786a3021217dc00185d10c26185c1e84619835a079230bc5d9057917fe4b689490d7e260a2dfc5ff1336269c2df887710bd17fe4cd85ff10ae21dc4a489a6857b263c30282bd0c0517fe2ff899a8c27266c379834b0bff216452d885c8b7717644b888a88ab3147c29185588b7300c44c785ff0b9617fc2fa80c3012200c44c7802f006a008401182d30b7217dc2ce86b303d21b0c40384b70b75183e28784d68bff183c2ff8031131e016c010801f041a171a307c2d30bea00c44c7802f006a008c2fb859d0d52264a2ffc5c505a617d4011802f006a00c44c785f70b3a1aa44c945f78ff20c2618489968b7316e44cb87f9061117d64e3898c8bcf0fcc0b845e1914e297445245dd9b4e0eac6d445d18eb229243ab44079bf6101c6fe45bb8b7626322e6c5c50b8e172e2a289968b8f05dc0b889d711ca170c4cd45c588a2265a2e1c8bf0e3a16ca2e0c65b0cb20e3a2dfc945108e16a44d388c50c7e23d22d7c7990b5d16f64b589828b77154c51285548b731a8c28985288b6f27f418445b58e3a22fc0b8817711ca275c4cd85b392e6208c45545b1833207922d2c5cf115914f62c085a50d4614f22d7c797071d16b613982c707a116ae18389968b531df43bf89a68b4b07a423986b30b3b14a451285268b071bf44cd45818ff215fe18589968afb1aa44c9457b931e180c51986008ad7251c4a589a68387305c0e18c188abf1dbc524876c8abb263c300875b05b213fa2a8c7f113291536374892f107513ee27d89948903266c28084808a97) (ReplayFast.packedGroup 6 0x219e617886398362186602885f97e221765f088079796130e5db84bb88662e8a253cb4708d110ce3808433098612ec5b48b45094d10ce2198b948e032cc4269cb09163510d6550843489232a7c21a446589a611942488e1288cb119470d44d389a61c042488e108e03119470c45b98b7237543808dca8b7316e46ef470b8e16374c3808dc88e1716e46ee46d38da637443808dc68da716e46ed44d189a21c0c6b444d18ab235d2267c4cf0e06359a267c5591ae5133626687031ac513362ac8d6e898f131c2668471193913363838caa898f1c1465c44c5898a131c2388c9a898f1c1c65444c58e0a32da25fc4bf098a11c464c44c58e0e329a25fc705196912f625e84bf08e2325a25fc707194912f63828cb288df11bc25e879518b912f63848c6a89531344254879518b512a63848c688917133c245879518b1122e3848c6689131334244879518ad12263848c64890f121c263845d16da12fa243c433173111a623484c5097a12a45b5446988662e5a21ac48b0da611a42448435090e1c2a2cdc59b13250f8e410858f0caa08b219fc807067e2632139c27307c51ab63878633071e12cc35640ed87ca04cc08080ec8ed334c469986450ed1216e095870c90b3265c16283330e69154e206896512f50ce645f8542861b0c3419c855290af0f941aa80f101d901e61f0808900f11a961f086a4901f0f8428786a4900306541078451027a07c23edc3d30d5916f61f0808d00f1100e20187db101d0c3e4cb8801061d002600485bc87d714541f54855900e0fd2429c3e10c1d17fe00485fe88eb22cc46688a6872311d44c7438d871a0e440d944eb87ca13aa426cb430ad22d02421c2e713e60ba2420c2eb138e0b92415c52b143e14c2337c1e713be07aa336c9930cde2884336411988020ea407e817b01e60462063c0c7019514864158520814f0fdc0534395872a266a335c66b132519a633489928c17182c4c746d580021b52202c40511e920f641e8998907f21844cd4719800a1c6241dc8571335117e206845e90730c3c4cb480d861a265a3d5c7ab13291e9e3d38994846b000411a44f58122262c27a47a98f522652405c403101d0dee1bd899890130f94076434d88060d32401c3e100f11ff61e9802c87030e044cc437f86fe26621bec37d133116161cb899a873f0e7c4cd439d873a266a1cdc39b1335055e0ab898e82a305444c74073800601ca0a6c14d131d054e0a9898e82ab05544c7422d87ca1612003c00704591f9641f89988fc721044cc46078c0e263a300c601131d1826304898e8c07180c4c747df908626623ebc40d12f5156e00489828aab199c4c944d790722662062c0c5131912ae1f084d68947156c4c6448f8aaa2632233c00908cd010e02184a3131d1176255848f169610545a08b43169a15a45978b33163a2c1c22e448f891e1f5c2478b0708ba2c7c584848b0da611a424484350e16121c54f89bb15411f5e58c8b1d160e1172147c99309d224cc2cc8666829f053c4c7428985120a3c1c547d5933610ac4cd810708e51f4e34f84e90a590c7e18f857e860f25d418347cd931a086c02880c48c572f1c3158bc88a9b15344cc47cb86b60e2a222c009088a119a064c0c913191f1646d87c19152292c450470b8e162aca019c0331be11ef60198dee891f123c59c446988d22b7a369c6d315d91ede047821b03651e964ca86e90fe61e923d6c995063e1ba43d647b59b9a23746e742b999c60ae467247b39a621f4c69947a380520e4a3d0c63903260f443cfc00507251e56629821318a11e266138c0318151dbe671878319c91da63ee89a68ecb0c1c4cb43ef91da0fbc4cd4757820e0e723a9c42b010e06ca25cc1bb03660e74034862880b3016425c898c8e8b22e435c473f89ce1fcc365c4ff0d960f4239ec44d03e11cde4968929134d1cd618689f5060d1cae471863311411c5e0478715885606ca389c3f302420f52388c725092e1d62387c5d50bb60e3a386c1f703cd18f60d181a1071512963e98994891b17a42f5838e87330e644cd447387f618f2231c3d3091911662f285df071d10ee38e88b70ec110e64c9866f145e19aa21bc993126210662c78666814b024c052838a819b263423989c70199002e21b870d083210ec22d8b7308b2002c5838439161e129420a8b208017129420a8463164a2cec0058b548e1b10cc5ce443797622ebc3868b9f086e2e82386c45b16de130426484b588662e6a22dc4b50e1a123c59d845b08c62c9a386cb51091e2cdc5968b2f169e2d0c4e78b40891f116c5918b0708bb109c585445b884e10e45884427891e1c34387845b08ba1c2c213470f88d22b82386c6d315dd1c2e385898d155e12e4558470b955e0164558470998be001c6304707993e00146504705995a1c8465747038e0626346b0833f1abd1c0e6af88071ac11c066e188c11b891246706840d1c1d119670a80091c2d118e21c8b1508ca1b4c2318af288731244380846908711c063698af088e3324c238899b04b6324237fc99312621bf62cb86668de303f40bd81748daf05fc02581708da72ba40488aea8da32d045a186cf8aea15bc1e846cd99ba33c46798ce319ca335c4fd8cce8d971b8c3b046c98fde1fa44d3423b800209fc11d46c7895a0f42361c8cf1166229a11dc23b04691ae64548a4d11451ad63368992876b))) (q (ReplayFast.packedGroup 6 0x1812176c42b04ae0b8450082ec93e311ac52b46b593360e644f8839c83fb264c4c781fd0d6a164416c8608952b36246cd4a93931a2a4604780c49463264c4ca826f09ce19da303ca310c0d18e65e3863917912a3e216841f14d5282e3c08a0a951b20b4541461b9a62186c699426f854e09bc3d44a8b917e228a544cd171a5109c62e582710c412a1e4cc88190dd222dc4ea4a8584a60e52541c6dd0da90e8e4cd81b5073a0e9431483a303822692540c28d050e0e2a53fc195032e0e2a104c20903d129163b88a450ee529f60fb811d03d1157645f855c8c632f1c3188bc894f7012c0b74a799336365c2ee88fd1b3e36bc50f442f929a10bc4cd4a7798f61bac63e4a1b874a286a53ac02502d929ce374884494e3305c33d8c1894df266440c88b70b2a1532536c1fb03ea2692535c91f14ba2472534c33f0666140c256898c945b23cc44188f51a9623e42678a2c94c329844cd4a6787a21b2c3718a150ebd299619f83330ee212dc4c6443b8dd210ea531c4e1071d1ad64c981fd03ee1ad42c8898e94c3094c2fb4a5f85a21ad2526ca4d1319295e1c785890459293610a80c4949734a469e4a49842a291e09b81e4948701544ae4a37841e16c208bc1171349090e30182430c1128ce38788a2946328ac3024a2d91fa35fc50f8d8d1b3e36ba511c3370ec928866e683fd1b9d287e4428703080e221c25a85230991286e1d189a493c327844cd4a17841e2632507c28d050e18f24fbc997101a27dc1844a0d97ee302a505c49d1405282625788e30ee5280e45f89f58eb628fc3ae49f389c212aa4f6c4ff07a21b9421d49eb8b2215524f0c3a307ce0e724eec4dd0955275630f82d10fbd274e0f289dd03d5273e24e875b04c618124e6c8b70dd213ee3ac82470ec103064ca84fb09f2139c06049c98936158c29747ab89f20f4437187aa938f0f6438949c5932a1ba44a086209387127c464875893771fc424f89b4936f158c2d649b589d21aa429449b3931a085406441098f6e26c4084883a936310ac08387b6935f263410780c49287250c4ca49ad8aaa09bc35a49ab8ac2138c29649a9933225844bd473b8e861cec3ef49a3919e22bc45541b7836e27540dc49a1833e0674465499f8b2a220426b499d833224524c8c8cf116222aa4c5c98f02a227440ab4989827a04fc23b46ed892a118a36dc6db0dda1b522e2c5c51335174e2eb85d3071d261e24b846293070d541a9838a930326644a086e9107925fe27285610a590fbe1f783f312fb0f4427f86f30eed25ee4cc87df0fc61b942ca83d086971f8c1a5861e92f3205440b838e92ef1b7c36a49758d3a176434a4963932a139c33582a70f512586434886b07a1257e498891a837b06ec4e581bc805f00bc0b847cb86b21f2a4aec037023e1ff24abc25304692556079815492a7067c0ce838a926b0404404436986d20d9c1c5414d829a276c0a7492982f605fc1c949278bb222fc35c4915841a07dc08e81f08bef17dc4cd47458bb21d12488c92f1032246a485c5190955241e3f9899491970a44149838a903f207c410838e91531bd436a48839a7e349c43ccd091a2521d64cd842b020a0e52437cd871b39219e6c38d98899b35ec6ab84cc90c734d46a348619a1e348a42fcce919fd21762388cd2900f32fc6694709997e3362382c7090e091e8660e8c308f2b12ec603470797e6301a380cbf3181910ce2198be2805b00b45df46c5974a2efa355c02d1771183e5d28bb88b7716ec4418d368b77132c43c8d248997132c43a8d10899712f44378d00897b12243ca8cea891311c43838cd488e311c424484bd0996320a238c471198112262dd848910ce31222ddc4c310c630ca261c4c310c2307a261c4bb10be302225dc4bb10ba2fd225dc433100e2f92219c27709862f3a13bc02d09762eea016c4a708662e9a007c00f001a0f4c0298277005916e6318818d0f4113de3cc84dd07c2195c279860e89a70f9441086590b751036355840d0fde232c49f897a88af1b1427b422192ee254a040c221010103e622b80f8884f109c4544469884e2ccc23487011691129e21384a709a62cd2019c5b9006522262dc8888910b221444449059b4636d247fcda51b6523f66d18db291f736046c948f99b02364247acd4f09a123ce6978d4291e334b46a148ef9a5e3502476cd2d1a8123ae6838d1c91d3337c67a48e599c233d2470cce119ed23762638cca88df30f423748d5987e11ba468cc15185523165f58bfe917b2fb4600400b80162f6a459c00b17b122a659984a6884f22a42138b0c91532c2458f44659c0a1192264ce0308c913067028e08896b380c704445b88b62f0a243c45b1781002e22d800b178911762438ba888b722a425a84c90982117422d8b709153121c5d6488f890e2eaa232ce0708c9101e6fc8406806737a401948899bce00ca3decde50f79221e6f187bc8b7337042dc48859b7e16e2385cdbd0e151c0e6dd870a8da736e436944d19aba1342267cd5b099d15666ac85590e0635922acc5591ae1220e69088799a1a21d667e886f99ce1e56668870788e232f2263cc8d098d131664484c4897f321425f4705990212f2238c4cb0e0a1c1c63f847119291c1e3838ca28e0b1c14658446f989e11ba254cc4d0951122e625848a8e13311c24444cb90ce132c3848c450f2a3152384c70918c5) (q (ReplayFast.packedGroup 6 0x2c846a485588a13263402b8508942314b4508852e8c4f189c55442ff85fe0f4257fcb4316820374582898c92772bfc38146d592761f5a31dc63b0dc21b524fdcce313f63392431c8630999113e227899696e717a441388a096e31c7446088aa9287250c4c946b593360ea407f86b496df263410780c888ff236423f4b6d824a04a41c54b6b91b62da622c88a096cf165c45c861e81d703ac1c94b659816308257ec98f093e2bf25b1c07710852d860e681c313492d7e1ca80e707392d764cc85930c3d2d6601c8b5896b7264c49984e70c992d663fe838a8c6b124c23143af875e26921dbc42b0c690ed66d38da9076a0eda2cccc17161630620c8c98f03ee05420c7c18f0322269207ac0f50b32263a5abc08b10052ce61d583b913360e4c43d8b3896ab2c7c6c64b5393360fb41ca4b5193360fb41ce486d876221b44cd49ef85ce27bc1724b4f811e0b9a026c04d018d2d36047898c96971a7c2748528969321fc0018392968f194c4998924968b1f9c4b08b3f80060bdc1c94b3d9266155259dc04b07252ce600183d08df31be436a4b3782e626f40ba4b35917e22b22cdc59b13252cce10d816c9663263c07a81528d431a7435081508b37194c37f40f581ea166c4cc4b2b964e00a431f839296531dbc67644fb8ec213ec1ae83d0964f263406880850191064e3f88994831b2f1c5e4818d03260e4a577c33d0c6f023c17040d78ac218da04cc14f0132054206ac0d501ae2692570c10d072529e64c785971172180a4b9cd9711fa22142038a791b3e36bc38188870a4625cc57049878252053a2ebc51b0bae12cc4c34ae3889a2442564c40107a11ed64ca89331591188e3758aef0da912462488ae30f6a33cc6828ced0c4511762368bb5131e2e8454c845d177a2f4253cc49114f1287e2488a1e91eb2b8c47a44cd8f6a2b8c26646d389221b4a2accae30ab1223e236888e8e0b29dc382447188da29dc21a847119b112fe53b84be898711b421a84c3186d131653b84c491bb29dc46e448788da121a592c46d08b900b621a846d0059116e236845a899710d453b846d0996348a244c46d14ee10d4244485d886a11b453b885c8f2b11b421a8794897b10d42368a77097a33fa355c43508da1aaa591c43508da130c618443388da10d4219427788da10d413b44a788da10d4253441588da10d420a44bb88da10d425d8c0c918b002c46248bd801622f2442c491110900ce248803291131244444470b89221c2a381c4910e0523ee3da88fa91f31ed447c44cf95c6133a268cae31aa21342590c7b51af92c7e3da8d7e963b145428b838e8fef1fdc3eb46eb8dd6265258dc5150a2e11aa1e1c3c31182178258bc38b08ee094c17045838d3e160a58ac131026a0e2a589c99b1623041c0dd4b0f932a0e3c17c86dd0c412c3628885e50dd904f609e813f071522d63c48bef17ed22be45788b5134d2c2e33f867b07a12a0e19785aa8b071aec2f1869484b7096c2c14a3f8dee2a0a3d3c7a7147e1ea217cc7910f260e3a074c2f101d20e4a178c2f105f22692337c45512e219ba584c27f05060e2a39ac735132d2c165a1856916812c0e215810703692c0640989610fc507b610681ec95ff36bc6d8861d1b2e366a57ec6a90c052bee21a846d04ee0104219862b17692be61068af7820e05d257ac653033608340f74af3880e221c2918ae095e312344504aef8e361c7c1c74aed917e28ca575c455089a190a574c71d114d0ece43683b313352b9e4cb828115cb0c642dbc5b70afd2b7e45b88aa9167266449786e10c3d002e23688b314422b7c0054a2195322e7a3dacd77106235e2236cb650f6a2d945b38a2108da264a510c0f5131d1ed64cc859b16cd12463da899b144110d621a84a1092129de53b899495c735543fc8d5295c3382c2324adf88ba116a3d5c7ab13292b763158ba095b704a45684881932a139c3f3865a8093012401087fc88e711cc4cd487f910221fc1e84ad987fa0fb44524ad7826e04e4451495582f625524cfc99f13312b561fe83ed11552b4e12b832f05d5095611a8aaf04aa238c3b64ad1806e1ff24bdc99907a225ec372836f0ec12b3e4cc89930b2a19a4188883c959b158c24d89c9143b28742954acb8aca159c4d34ac9932a1bac2748620808f008402387fc94d30cbc19f84ff14d225f2563c3ed07a92b164cc8a87116e27343054ac38d52127c2ce4ac1865e238c5324abf9576041c3ba877700b20ff40b64abd8d4e1abc2d441af873606bc1cf4abb91c612dc3b64ab98eb60d1c3ac4ab78942127c3fe8ab58252263a559c05507f6041c09a816c93e3263c2e783908b430e3c22c85a113e12ac635886a903d204744c742c78aaa0b1c33549eb93261aa44f54aaf84a208d2556c03b0ff9098613082470a4d2aae4cb828b14cf0cbc3b24a2d872a0e74126809d0725285627f8a668c47340c68c8d291459182e27f83d10dca1d82209c42108250e464c786230b220e4450a860a948f08345234aa98c460f42553cdaf1b621774552cd951b352a8e141827f14fd1b6636c86d495432f1c0c38bc89457266c07e83a90a9511a66898d271a71109e4c98669145619aa20ac427082a11a254fc98f023a295a33bc4e90ced2a7644e889712352a6e6d388811b512a665e3818317912a5e69882fd1a65295e4c78393125200f44c54a0184b2) (ReplayFast.packedGroup 6 0x82c06c8b8e897b0ccc1fa411786fe045c0a1c37b02860dfa244cbdd176e2c1c244885f13f612f2579c05b11122bca640c83110462b1c4cd4c7f94fe245263ec86d07ee21fa5a9c42b16a531ee2c7852a8f8b208c3e24c799182228a63bc931170931d645b8819114531ce078814e98e3094c172405d80ee0174075433b8676119a637c1070379304640c8ade953f263c0fb88b7118226644aa8a9e93f727ec66748bd97ba2fa445e478998221e22636c9930ef61e0427f84e314bf31ac298466392e2208c49045318a5a284c29843118622297a2d6c6630fa614a412085ac98d715542d6866a98d303c449a4bdf932a1b8c6234bdd97ba066c5ef48b59806303c45a4c6786662632632c455089a248a631cb551b3d31864cc88690fbd317e3d0870493971bcc3b942e985d2272c1754c5d88a2291a62dcc17038e306262cc11d03ee2bd25b2c1cb17de30645fb8b6498af083c4e94c55841e04ac0fb844b03e127e64cb883913f2203251ec19b147a114c5234c5388a2291a628c92901e6054a167c2cf0b55313e21187b6989b2c1c4c68b2d160a09da253cb07094d312e5fc8c0b17a92f0e0478bc298932c4c66d4c47932a1fc4274865a988b1c8c392838e98870e2c620c08d05c130fe4cc88b70fbd19463278651071d129e2538415160a2cba61ec5c117e930de39787330a51256e2f4822c89eb0c542bf412f825e049c27e445784d20ddc27a895108ae256a5c9c313172530a60428c28930f263c01b898695930bdc3f08ac88c6f10ac31b4c3384ae10ac5774c3199e21b346718ce50f0e330c3c28c2f8b3230ae2458c21186930a617e8842984f026c1c9407f80fe06ca60dcc1b1231307e02c80530ee5215e4ca84e918390416082885689172c7c2454705963e1c12254cb1f0951235658f88d488df2c7c2374489963e122242ecb1f10b912f658f84bc983b26544998620983728ec4914c158b2a035a609c195076d3036215808705c92b26564839296172c2c0de4c09904623644554c078f960f5c1ea4c0585ce0b9419f825b0eed2ffe4c984e90bf92fd610681e497e701443fe4bf18896291a5f6c08f16dd2da64718b688743041c1d04be585d601ac1704be3883e10b44904be18336194c5234bdb92661e3448e4a4d931a015c5264bd98a261a7c34a449d89fe1b2c24e89f490db21b41d9839297af2c2c4c94647978e191c5e4478799c61e1c6724bd598462fbc3834b4987662d2217fc24305fe18225e7cdab1b5a18746c2886689df369c6d4887d09dd2f361bd80f581ea264a3d5c20504461eaa5e5c99309c2195c2aa4b4990da2d2204bc20f0372025c0d94bc58d6215525e1c20f03652d4e4cd810716a52f061fe88d917592efe09c853c8187020c0614bbb8caa195c1c74bb9811e0ccc17044038ada100a2b9c5730936149a58fcc430d62310222dcb1f08b627945de445b88b62f524f2cbc717922ed44f24bb799f62e5467c44ef9b4e13bc6d443fd87fa2ece46c899a9763264c4988554975f145c3764a559326194c49984e901ea1a7c2aa44d79332165c37482b789ae295430f426584ca0adc1c74bad93361084286483d933220f452087e28a33146428d838e975706040be89a49753137c2554a35915628d44504ba788a204dc0f84ba5931a0ccc0144ba3933611cc1fd825716ff28142c245fd932624cc354865516fd17ee2fd85fd0aa92e765d086c5131e2f4454c4b9b83ee161e2c381e89733144c34a4b979a7234ec3d98d1f10c1169647185a4972b0b144cb47db83ae1f6a5c9c31713492e4627285610a5d1f6e38787da946722e451948d191a2300c607452b933224c430f426d8a5609b429440158022005423b824f065e0b825c0cb2d160e105249bc997057e2a0a47dc7250efe233c2598a4491f326642bd89a7126e20f23d1c98d08ee0ccc31f87a2897312e44cd48f591ea23ea268c4d111f512fe26888f88917122c25f4487890e2f5258fc45b17ad23ee58f88fa898f2c7c6c744c5898a29dc2638ccc967313146644b13898a331a358c6b1132528b6516899a961b080c586463b83c618ea311c201105a188a580cb011331160e289858283fb07dc0fe496392c6264a571c7f1170111fe23f899a95a30b044cb4ab588aa2b8a217c94d085e2c4a4aac955131d28fe38d8a3e9563265c197827910712a3634f8ab094cb1a7c35886a9156a07a24cec723151926161978a64921711344ce47a78ca213844854757933610843ab44b18e4a12c21d7c05115a10eb66d38da9075a0eba277c3bb16710e5e3d389948477065c16185bc82170d4c15f82530475038e4cd80e302160e5a26cc65109de1364485468d833604e434681e480fb11844c2807c8d8b223c3624b8f931a020c0644b8d929a248a55cc8bf15712e2e37488b70eb12e26499891e970f0d8c1b2838a970b194c48d4b8189d22e025c1c49b0ebd2e0637489410f5d2dfe2c5855496fb264c27486a90dfd133e6a584ce96f720bc2854b0d961a26625bcc13516ef01543fe4b67903224bc4914b0d92c2165441e4a79931e124c53c4aeb90462baa258c4b11619214e26f8852927f1fac40547d7927e1f5a209c1990825270e5b38998937b1ba44e140cb931a03244de80ca96eb23d447c4ad1823e2b42590c61d133526fe13b80411531030e4c680c9137e030a554cd390ab3)))) (q (q (ReplayFast.packedGroup 6 0x1be2137c99309ce09bc21344998fa20e5a1e5c32709e90f264998b84878f18cc5e6428f9326250437e410f982e072c60c40bb851e043c4c783c9078e264c5ff893301762c6c4b885170a26194c17c898d07de246a05dc0bb07d909660cd820f03c902ee4c98933021e263c35484e907920f2c1e3899b10461bbc23c8b1f07de13341a48587041e02ec0f2819b153a246c36c888b0932181412c85268ddf266c411810f131e2ffc147898d0a221a2c17c8a3e8db3264c35489eb0cc3258c1e845fd8e4e2eea147c7f1051d102659f89fd16010a3e087898f051e1aa44c943c5841e07921dec6ef0db10a3e087898f078a0ef41e483cb078e32044cb899309d224cc5f5819b0dfe27ac147866106f61024500899309d2043c4c78bff0bfa2fac4c984e9021e263c0cd86ff078a0ef4147837b0812198449983f307920f2c1e38ac7133632041fe891b14d6079c4b58965111625141a1849f0a0e2b9c3ad4a01931a0ccc5008b950ec9280649984e912362a744458a01160d2fae4cb8c5307960f1c1de83c91902043c4c783fd12e2176459a45fd8f261e4417c83d30bf92cd638e8b3486ff0f4c35642bd931e127c45f82bc84170e041bf89430415196e374865a9403263c24c8a010a6527ce04889f2848309042964be19602215a5eec99309d210da5e7c4e90833250420c4b3f8ff20c2205cc0bb0172053a580c7f90afd22a637088a8938b13a44e24ab783960e4a548ca97072626ae69882f71a65226e45b871d115922566988d33152e2cfc30d470d8dd21882373c999040608442ca8b008d9726643738c60868b0bf41c941cf868a221a0d2c4310842248a08bcc171841043e4cb810f09d2264a087c10f078e0f2c08b86b10b0d05664fa849b0d95045e08781a502b2045c0cd83c7131a0f2c2c381f7039e0ccc16387f107920f1c4c68479011e03241a486ed92c60f4424d8c848ce70ccc54841e7912a226c48d41a59266264a08bc10f07960f1c08b86b10b0d045e38e83c903ce0f1c5ca85ab06121fe43c8899309d224cc0ac819b021e0f141de83cb07fa0b1c2aa80f5064e06944c98ac703e6266c5348b9b0b0e26ac0fc868b086e045a1a1c7f1132613a42ce849b058e297c63686e3110e0d0c3d741e783ce1fc44c9893302b2066c55b8a6b09d2043c1e283bd07920f2c1e383fd19022b1c48d899b12d625944a28b9b13ce2a3433082c70b3a141c24d8bdd12c60f420f3c99309d224cc0ac819b021e0f141de83c907960f1c5418b9b0b0e1ac41978661058e15fc1cb87f9054e1bb42ce4159821e0f1c4e98bcf021e0f2c1e381e7132613a449986b113a61c341de81590ce614444c984e912661fc453b41598aaa1fc40ac4bcf841e263258fc7f9099919ce58f810f07960f1c0f3899309d224cc358870d07fa2f3c16387f1159a1c746368a5f0ce6221a5eec8230de6246c44d8886979f0f1c4c98be0976f11dc2d54b1f878e0f141e483bd0e252a0e5ca8a828bfb17f43564b07869209bc1e84045904613a43f88a3f00892b0e3f88b0e9423284429784a1029d2ade08783c7079614f22d6c5ad07a129de32a8657161d01165dd84950b3a1ac457a4021804201124dfc85d10bd25ce4c985290a62126c55b8c6b183e0d0c5ef489f846e149a443c77314321dda376c3490c4b126c1e8415983ce1ac45248159131a2b0c2ce84a11661166e25986ec897b1e141e841f383e6081e10381e8841307cc10444359a1210d2134c99b1b2a366c5e74143910e148a087c3bd078a29540a183c9021e0f1c289898d08f22c6c4b8826912360fbe25e899684d31a3c0874143928624bc1bd410f94aa0f141de83c9078e264c329869f09d21fc41348b95028607e40f981f7061216ac294810f034a125408b843705f1050e1348b950d3e194c1de83c509d2198449982c70aaa265c1e483cb078e0ff42dd8aab08f20c244c680b9063a1c741f7814f0b36050a134c69f0ca60ef41e284e90cc224cc2aa87f104d207dc64442698d3e194c4b883bd078a13a43308933058e09a41e483cb078e18940cc891b190116ee27489bb191a053a134c933132e194c1e283bd07920f2c1e383fd113e225c2f585e905f22b1c54e899b058228fc24686a504d229a43b244cd932e0ccc185446d97ba2c1c4df4435976e2c1c5ee8b1f099a29dc21a846d0b76351a02dc05b12e512465db805b09212bee5ee8b0715f5287e02d8a1e90bf2edc42f447197ba2c1c58f847089872c1c5ee84c291d72edc47545b5976e16d2016cb070059132e5db8b0717ba2c7c265485d960e2f7442e4795960e2f743ca46ab960e1aaa591cb0717ba2c8a219cb0717ba10ca13bcb0704ed1056583841480832f7402044bb97ba2c1c25d48c597ba2312005cbdd00162fac600440780b6101a291c05b0a45324e5db8d0297d32f745f44be797ba2f9a648cbb71a09323e24688ac991b1fc42508528938b1fc44e245ad8de632344be43ef8fe22b1c1f8899b0b5a0814111877b0de632341f745ad932e13a434f85ad14121d9402185f9064e2eac5984c8d94321dca5e6c7ff09661db2330c4391799141e33085070b51011602287fc9413144c06b853284c309845044c8b869231aa644c3490b59321e19b85aa990b15d42934c838076003a404c0f110112f36335866d12862f325c7c03b17e5082e07a855481b3) (q (ReplayFast.packedGroup 6 0x310c1f0825b133a287c3a78856890b11545bd871d0fe213a4499839710ae0d2436e874f0e82287c2d983e10cae0e2c5358aad06ea01643b9877104b612141c3869912b22542152cb7b10322b7c6538c44854710ac12b8c4300762ab415282a289132ed454c848895cb2b944cb4b6592ca22ec35787f6957b263c0fb811d0c26295a544cb091559210612688409463035c345852e943f116431985e093a323b46948cb8831b01040028b65031925ce5a180df1681192640c8ade8c4b26646c285dd0c910e064c78997023a113429e437d93320e044e8837c831f063c1c943439326266c312834310460d1a1a1c343132e263c485441784b6221a0ffc3dd082e07fa22fc21503e107fe18e81ff08bd256e08d8c688ddb01644ae46259336208c4c78993132e0d0c31281f70b0e0472312cc3718b1142e4a18c8a86870d0c4cd83fd0a161a4c28b86910a2a141a285c99b1046264c1a187f10d3e13a429483fd0e3a28e43a688568a0f16043e0434792e20f221a1c99b10460d0c4c984e90fe2265c4c783fd0a160d0c5d08b2508b622f45f48bef17f6234458c84a7173a2f9c5fb878911aa30b461c84a9098a264c27487f1132e36544cd8d1f131e0ff46db80450dda066c499819913ce065c0ca8de1123a246c601894512922594605871d068e264c27487f1065e2a042d5834908ee29942ce82c712c618921a3cccf0ede256c1a388e90d16141c4c982c71519141e2488887108e36a467a8d850a0e126c2ce8a8c8ddb0ff44c78993133601144e9820c8a172634199850b09d21fc422a8c370f8208bc4998a768a17142c0cd89330332279c0ca808f123a26bc5b7843119f611dc1a48a65058e1bb2285cc571319141e6a28599184230d42458b3919b633c464888eb0c3623b45ba88fd143e36bc6cf8b55099e34f46848a888923264c2838abd0cd50d0e4cd8823132613a43f8899707fa142c616899309d21fc44cb8d9513360ff46018973033606644f38197032a3784499891b0e3a0d0c5c88679092a28c21a1c99312662fbc58c84a7173a2f9c5fb8c0b131e01143f88acd1a8a2e84592845b117a2fa45fd88d10f12235461c84a9098a13a468f8db70a7233e46c28343132624cc27487f1065e2a042d5834908ee299452f4343999e0d0c3b7834711d216646108c3509162ce466d8cf1192223ac2488cd71986331465d87050f421c1c6738a65196925ce1fe898f132e264c4cd804519ed142e4c683330a16066c61b8933041e023c0cc8195135e24745f0843119f611dc1a4802514ca25cc3c08a5e8a1726344c9899b131e0ff42858c5699f70ccc5dc85ab0146009453f4c3788aa1134499891a8a17263419984e908aa11343e08ca70a16048c62289330b66319445d88b1041e023c4a2894903de2dbc35885cd0a612f8639084e90b562f8423b8a65186d33d645b86e90b1e2112518c993183a28c4587874d19e933e627487f10e1933de4e9820c99eb0aac4534a0f865e283c1fa404588aa11343e081231266011448d4ceb80b21dc2665cacb0a613296652898c90bf332c38246f39316055c07a861e86bb217c4c641cf93361bcc0e7883e868f1bcc443835d068e1eba674cc1718322ade0e38ab699cf2c645d0898f131a2cb4582846c99c3266c43486f3107d29c660b8c1914e2071c44a4a018236280266fc333169d336610d80c499ab023c10d80c488d311a42ac4639980630845ea86390b31334e60b8c190b32072c0e3879e99a3131c6cf4ccd8a26319c39a4ac99592265a665cc970f4112f66718ce50f0e12f231cc639008121c64388aca848309042944cb190fa32c2657ccaf072532865d0898f176a2a646504b299652324a664ccd71951331e4b883fd10321c7456f4cc19a6234cc179836f85f626920e7c36f039d32fe2358cbd88b21f0265ccd3d16ea133c5aa805a996f30e42544cb5932e1154659c33308ee1cd23f3c2fd0fcd03ae02f80ea97a32f445f349579612255a621c477188532c644a8aa8995f0214656c2fd05c532ae12b8477155e310a620c5b917910b261648c40995333b46494ca79266195c48d4ca5843611f2572c27915c9328e4c68a5709b61462650c60f0081327e4cb82c114cf299c4cb4c9d9a6234cc54882fb05e6063a0acc7f102b128e64538a3911552cfe38e8b3e970b2e146d44c9b80822fe264cc087036d097631f82e104b6097225dc98d165a2c1425d4c9780821c1a64acd311a662a5c3f34ac986661cd23dec2a1053e0542291c7bd0a451f9e3f38ac8990b33b46498d128e1b24bc3864af38dd230fa324cd1f1a322bca175cd271551092617582e704921922636cc3509152b861758be515c1318604780968f2b2c644c68b2d160a1e52579cd2911e6220c5ba84cf11fa2d546cf8daf0e062bca60fc08f0f99300612782348b771a7c2dd4beb90222b7a5cbc08b01892e161dc83bb0725056627f8158968f126c3ad4b3f90222cfc46c8a3915bd2cfe46c86828b6f16dc4cb4b1f9a2a349c6848b968a33021406544638a320e3c25984628b47208c4b885a292b7209451f45a38bb22cd22cac6e9116e16522c4c5890b46256a500c19d18d1192e325850690bf023c062485d871e13ce27987a68dfb266437488b71282187a37cc85d0912217c15c8cba8ddf208c4b8894d168d16562ca884489eb201c42f44cd8dba) (ReplayFast.packedGroup 6 0x208c41889930ca624cc54783fd046a13843d3839701220ab426c825b110e13fc34f82c6855b17dc1d48cad157908d64c7811d03ee20bc416897108d6123423183d315b2010c1c588c118e505164cc898f03ee04740a28ca307520df20edc34300460a94663899913260d1c411882f105a20c43298933151e25c40ec8997131e0ff41f383f90c261c740ed825b070a0df415783fb0e3a264c1fe8887055a138411a869f058d0abe4c68333028b26344cc898f03ee047410a8ca3164e186408c8a9f07ba051445280d5091a1a444f980ca855b1c7424684630e8e2b620edc343054a008c663899903b20ab41a18023054a331c4eb81d913260d1c41188311332194c4998a8f0bee0ea455e81db03c21d4a156c993068e208c4c9865312662a3c41885f70752263c55e891513ce021c606807b16050a960ec8997131e242a0a9c1551372054a151c45d17cd09566778c92846b1e9c26c809109fe221c602825b05c20e5c19f87e10d8e1dc20ecc023132613a434f87f1046a264c011865303b2265c16089930686008c663899901421fc434f84e9131e0954160841f0fe2264c2748bb9070a1c741be820b12862304163896302b109564c68513139214c4226850b082508d61a389330ca62c6c2aa8c890cd507664c980230ca60d0c0118997198e264c4cc80a1131e0f7c160841f0fe21a7c274820b070a2ee44c68513139214c42858a5506f5069e26d80ca82d720d44198a38825b0b042268ac8822b11ac1a340a190620d441a3405b832e2c5a011c3430856263c011899700b6008c4c9898f023a2e6c10689330fe213a4546859d09361254022405b931a023c1998c570f9a069a022c993069229dc163866080470d0c215899703b20ff44c983810686008c4cb8455054a266421f83fb199e1dbc5d08b2508b622f45f48bef17f62344616846f08ba2f9c5fb8789187212a426288e9041a263c08e83e7176a05ac274842b126637846db8d45008a066c0cb819503a230dc41888230c26365c02d80a106660c9c5c08b6119421c046108c35180604b2050c823133210ac41886130e3a0ff458b83d308d62c0c33c80a1060a009442181150b8d02864cc842b0c260fec1f3816b008e028412d8385110e0df43c184ff028a10041c981c100f601d44d2884306020d32050c2e30bee02841cb4045960a264c4cb8455054a2e84592845b117a2fa45f78bfb11a230b42378789187212a426288e9041a263c08e8a991bc236dc0f781f71632300c4d884bb0f2a2cb46118b23186a1c142458cc516721b3466b8c9119da23ac64986251b2e208c02241d9931a023c19987cd1362069e0cb8195162d04b6245870716721e8466d870519e233146488cd711d632a4312411580f624a2050c2fd0c51016e4c78087034e24a408c898b0b8e009c1c9402382d6264c1c0893316ca13a41a1842b07fa07640cd89e7032e06540e881dd14d6265c21f8ab5133202840ec819b0702264c4998997156a266461b883103ba06540cb8343085637846168bef131e0ff460182350e3a12dc6a28023067e27f4181869904aa121465d402393260d0c1c081d9032e06540ee819b132e2ad44cc84e9186e12c4235845516f620b434584ab012207442158b1700b6008c4c5815e80b7264c274838103b2066c4cb8c37096211ac22a8b7b105a1a2c2558091068610ac0cb8195162e00440ee8ab5133208d466788231bc230b45f7898f07fa121465d876f17422c9422d88bd17d22fec468846f11ba23a46a2898f1a12016c5f38b9d1702129c58c83ae8143263404783330e3a26bc0648b1700b20ac400f898b025a02841cb8375022a0b8c12d87730abe0e1c2484115822a0dba11ac45515020bb20ecc99309d20d0c21583811266263c1fe899708aa2dec15282a30246049409481d90f8211dc418871d07861864156882d10620494094847709621a2c2358bbb09560f84048823516d90ab64c6808f06660e5c61487a28547264c1a183811a8a0ff44cb8455054a26646f08ba1164a116c45e8be917de2fec4688c2d08de263c08282a3197623743b782ad199e23a41c6899306860e044cb845507fa0a944cc898f020a0ab466782a3197635146168bef055d0e364c68b2f011e083c20a8b9d17ce0e34684805a846b2c5c129830304690d162158257065e0d14655469997422c9422d8be917f6303c3b788bd11a211bc46e8ccf11d21c7422a8db7067e0ccc4c28abb17021e043bd8b9d0b322f9c6128bf71872302c2548c21162630d466d848b1862330c6488cd711d633b464986251b2e208c4288c64855f24cc258876f17422c9422d88bd17d22fec468846f11ba23a45bd87f109d237846848b0f194e208c02d8be7173a2e044d8405b9b2e300c4cc85dd1b0a347c6db8bf7116a302c61c84a91626336c6188c9111d6345c69488f316ea189402d8c9316aa33b42678cd71a7a330c2458c3514e23082156c2af055a0ac41768b4d135d0d161438c4285db0cbc12b842b068a01241e9832f04ae2dec3f884e9085624cc1cb8b0f14ee329c42988311046024435a82ed05c50d16655835318850bb62f383448547263c1a183fd13260e044cb8455054a26640828b7b0fe210ac08583df0d321fc4274842b1266095c19782790546310c1cb830107a6320c53b8b0f05da263404888528d33121418182831612))) (q (q (ReplayFast.packedGroup 6 0x19aa531c58f14c530165ee82f89803263419988cb0116032a5a7cb95169d2e0e3c08b829413081424d8a088a3326340688518871b300c1c647c98ffe13c43e44be9931a022466c415382a6263a5f3c7f107d523ce65d88f2964713945ce497790620d441b746f78dee25da550cbc717922a8459147b781f61eda5f0c431011e18fa5eac19b17e9026e173833f0ed9025604a809b03692f4e0bf804f005d2f3e53f8bf4978b10fc22389a4971f1c7446083d918112d3e4cb833313f1287e50f828b132d135e26b8998943f25c45c78993143e20c41e48b4f132d287e5c7899312e21f5450f8b4c973b1fc424f852695c30cbc027805508ee2b825ccc92f17311c5608387148c0b127c3024b99903e246a156c4d505590bce10a82f28b7f1c742df4a1f92b2287a495c2bf125520460468aae8b27266445c88110b252e5e2da88ec971f265c2248c9e9713092c2c24b85975605d25c0c12116bb24a40bc486b89c20a3a2c9c9990b2621ac332433b843a0cea5abc5d3048526f63138604818324cc060466d8fe226f226bc94109ad182637089c285b3264c2c8860905b219b25a9c2ff0fc5135e4cc88c909ad2d461978057011e086c0674b4f92b22a0a5a6c6531266247a1d0c42b0741123e2518a29091d0e8612b83a08ba31fc424f85d090431a8c5cc458d933223242c688210a992d264cd810716a12cae09b845107a92c8e0c2839289db086c2764b1f933222e440c861e96230cdc4cb485d8ca62e22264c66d0c12090c264413b89aa2172099c13b02652c3610d8aae86bb263402b821b06b92b7e07e8b509447265c1458a229057124c415441d96ba13ea19dc41d06752abe2108a9f820e06ca53bc42116211c4e1ed87128187263406880c286bb263419e835c87030e046d34a71931a015c652413382660e2a527c057066e1e0c1594a1f972a299a507c71d116e20446474829905228fa48fc91f14b6246a423c781108e221a500c98d0436023c1998b2a93fb30842544507891a141a4f9c1190725255e4ab838a8a472c4c29149e980b2157a3ebc5170fad27163c98791091a2712150c315064e27e214cc299054220e24e2c913121e1f0200cc0191389275e5278c46938b005c00d8a56937333c435a46498e3a19224cec7551155261610a868c92fb262c5988bc492b311444cb49438dd21d8a495c2871801068e0d189d291e7333c3b784f491d7265c46583ee91bb0c5450d48d58fe212542e848c38fc22f7a45ec5d70715056638e81588d9f0a1c36748a9863e13ea232c7f110ad101e2038464900f167424d85ac88bf18f422f471b900e264a2e5c2c10b9518be38d871f0c5d12664a0849886f7300c1bd48738d3e10e2432c25b0df62ee23edc4ff0b59172e19987da8933139c24c44fb84e213ec2e5484396ae232a0c7c2f7031d12b627f897d095a140a41ac8c310ca1f7a34dc69b0a5920ce0958b9a833f2ce466d4079833e01e2403c4e90d3e0b1a168c8c107b60f643ef861f05a213ea3facb430b9a2d023f5c4e50fa21eba3edc423169d18be1c789790b1e187a264c2d909f112d625a84c889bf2cc42aa42c988460b220c6c4df0c41045e0c681168c5b18b431789a68faf1fc424a8b4a8f0f2b3427c464f9326193c34f8bce8e7b206c2d3445f83ee047422f46d3882a183a291ccdb05fb33c434c40339b16366c6d88703006612d429184c883db04740f642f38c7a1cf212acca904aa1e1c403859918bd063e17e82f3031d148e29186d31b5636b42ee8d8310cd1eae65d86388f431bd424147959a5634f2386c04b0c511c1604780ca869b0c541a646398e121dbc654418d980618e40c68bd48db331045e346d59b4e2d246d443f5932e0cbc1fa46cf85962aba366c99713d2283a2c4c8270c9e16222cdc71f0a22166a363c99708a22b9a262c8d5098911be23784c4898311bc46e4407880e130225ac40709691ad664888ea8d5f324468c46999922345a243c48717d1116e22d8be8895330ec254469197a62f9a330c3490db118ee51d8a7684df09bc4ca4625833630f22d0cbbb0b41188e38689948baf2e5c4c643cb8796265a12cc65304b1168e46c85a28b4f1e2c454454b83323152285cb53133513660d487da8987084458644bb83ae18ea257c1e30c4510f61a7812107b22b1a096c12d132d0d7e1af8a0083ff10f40ff44ab938a2652201c7eb0805122e2a5899a890b1c7c2eb44838f22267222ec0f5090503de07a80f6883f2c7c4ca4265845e0992039c03d01a605fc0258072854b0a9438242ad8b020ab206ac98d01aa0322026c98d01a6013220cc58f06dd031e2e680c68827149c3d586ce88031fc45a584950ca10e1e141838687c710644c943c78fea1b521e1c11f02360e2a1c6cb230e090e1e08f8b8e870b2e146d3438190e636a20ddc1b300d206ea06cc0d913190df66018c4a86f7130c245436f933222dc374861e86871bec1e3430584560e3a176c7550e721782170c5a707c50abe3c084af0ef10ab662284cd071d08d63f888bb046901060208700854b2fbc59142358d5e1f5a0edc9651256248a0eccbbb17b50516226819918ad008e1fe89930686008c4cb81d9054a0d1c66389330ca625c45478831105a208c4cc81db13fa0f9c1fc86130e3a05141a1899703b60afc16189fd00460a94663899913260d1c0ec83fb0e3a) (ReplayFast.packedGroup 6 0xcae4cb898d065627e40898b6e86db145428b899307ca0db4076835f163a03d44cc86df12f224c44d684c30aaa13fc28e851f0ebd0c96036844b0a260fbc4c641af86da13f2040c99705160fd2036c82300da144c4c6406d8b1a264c10689970d2604ac03681f11002065c46583330b5626545ca8b4c80db07dc28981d303f216344cb8333183e1c14036851713261a4c100825f132901b658e83e508ee333416885ab0226210c036807d835e01f404083248b830e2c3e588088b7b265c0ca819711960ccc2d5458d88a2265a1a5c9990b2e22e41a5457b962a14f228dc82311b22282272c1d70352137641188d915e10bee17d899889af25345c68a3b1231095665482550f0a338a24cca7f148d123e393873c88db01dc1c944438dc61d8a20ec98f0ba6180a208c97108d62a2a207c82d08d612cc392440b8856310a1b5c8e706d50f362218270877f1374298436b900a17fa186c3ed15ed0b462898c6713f109c6198846684d7108c12440f3931e03cc0bd815284cf011c1c5425f85f20f2212ec99b04ae21d207cc121158d03de57d846d131d02ce12b8cf68163144c27287f10ac2026624f86a30a6501864cb835713321ba4418892f06c2266c3c5836d0822103c6488061013202c439088cb07c21bdc1c7858d131e216c2e080b312da259c2de89990dd224bc3c584610c46264c21b87e90b1e1a5c47c40b3925e02344928803129225142308993086e188c34b86c88163018438e8270813302641e985570822103c2de409980c20d5c4cc86e9125e0d844cd840f1062324423089930c461e94261830d061227dc4fc87210666263405884b3093213fc281406186da0dac1ab89990dd224bc1b0899b0822102c207883119221e3448b8aab01660f4c2ab85bd08c201844c98acf09ae02c45a7833301320fba059cc910f221e4c487835713320d844cd841105f216344c78a0f10b502c6648841106ae0d844cd83d30aae264c26b898f10b60184230840f15561c7c4cc86e9125e102c418898d0966146c0588aab06da0dac1b08357067e215404c880c8163140c3be84ff0162099c33886b70d7e1cec3f7857a816309d4135848e813309741e683bf016202cc12f8099029e03e407b427184e20d5c4cc8411081e324418489070c461184046880284e3103c648827106da0dac1c583d306ae26641b0899b08223244487879305f21e442c6898f141e216a138c3090632241c1ab89990dd21ccc1ab8999125e1eb418c836b1062241c3748271027a0b4445f841c85a3263c48386e903ee0b44021814f01ea0dba399c8b70eb1121e02c84b7142e0312216c487178e116c5928ba1173e278c5e44321933610b44a841af932a1fcc19040d181a206ba27dc31909f51cc639886e30e6626f2317c62f1331169638e85a488c711dc4ab4433891a118a1bec43306f9290e2198c889413080c50442d985b2263a4e7c9cf131d23ae22588ea8b2b25042ca45838ca6160a3aec2010eb90d0e0d483428e4b06a43924835993e2662389c94d17c1030e061898c8def205437b43a187f60e82150c2a1132d09ee13d87128f1720d44cc446588ca265224cc499132913363c584cc8ddf1e34377492d9242294c48d448f891e2632414c28d14851b3e3c8882889e724b45b2436786ce1b3a252c78f09e50c363fc830c8037129469840178036005c5504cf788560b8a4bbc99b12ee1d5a508c11d15f11a6e2b2869a8a5b14b43588a10983f307c4c6450d87fa23644cd842b0a191c16382898c99eb29fc5234cef931a086c5d24ced91b2226a673c99b0856184a507c8d9141d320e2c58c82835f266c31481af0916093407f84da850f0a1c1468a7f050e2a045b6810499b322fc2e785e0998f20646494ba5931a023c5d24cb9903231da0a6c14d131d32b64cc8813126226a203fc09300fd32ae4c9859717761aa45d84c2782ea296461341eb8d621a8c0f549d984860c422c1c9710b050e6e4cd839f13b20e6a419c4511065271e3e589c68c2f263c45f849f0c2d1d764c7870f117e32aa182c2b5060901960378065036901ae03d806b03691d0e19f89f884db1d1c27f874304d912962528d3289e3263406b83d109e2128a0b8c04f02e10cd610a86d686530ca419a875c9957162c57e4baf80b21dd2392c725091a2eba651c20f14fe07921a1c8d9068529660ba802b02d9276e52c88a482df276c0b74ca190620d5c1a88bb315d1247632989311239327e2cb89310fc52a2e2ec8a8a90d721ac4c94c87990e265a072c333132d025e4c683330582083c5dc85cb011e00a407280970725324e45b86408ecf1d9c3b142e584b61bec1724c918892265a647c52502ea00ac5164c8986fa31b22d2c46b117e1692641c69d16792b7e4cd83930c522b7a634cd3b0ab1315604781b68187086c0614b3d967a264a37fc6ff132514ae494839301fa2cda0dfc107043606fa17dc5970a55063e17d818e989705ec07d81748dff194c34e86fe97a704841f98bd2862326b418883d094b329644514c418d6207dc294407780ee019c1734b85823a2e1261ec4770c6d018e03185aa88c718cc2314c3b865e095c5f24af395e626621bec4a7111e2ef45e8837c9873266c12983630a1530d624b82f8949b263419b8a4c8fd71fc43f54c319b2a212c6cb46f3931e05fc01e86f289f71fcc27d4c21854e)) (q (ReplayFast.packedGroup 6 0x244c5288383092e265c485438389d21fc4279869f17b21a6c3e9871d0d7e159c06b8a2d0bfe269c1c18bde8b53125c4cb844d023a14f22b6c6b10bfd152e46c8bea89b71fc424a8c408977264c2748b3c895f1e4c3c88bff05f20f4c3568bff05f2125c4c684af132e05142a587d7132512be24b8997131a0514489890f124d125e4c78bff0f2618cc3c8898f0e1e0be44898917121e29444c984970f261e4417c83d3131e04b4356898c892f125c45f8b35081a27d446f864b084e1e6c3ce871088cf192c2134441999e335c59443ef8efa15b440541b7931a0cdc0db43418b52269c4698776825f08cc44f4127932e049c09789c0843f087c1a08466836f263402b8be8803b0074289898c821303cc26d406f8aea15bc50a401d8846023c00e899719220fbc4d081b705821cf4421806f0f6e0a4c10d89951326108c28986ef0f45007646c89711046108c00e899706661104084871d16e6144c58e8c1f0002254a038c98d00ae329200ec99500e200744a68513131a265c21884af19220fbc4d08096895f01c400e894d0a26263421889970fbe096c04783330a2a24244818a5b11b21c7426e851b0fe628d425d84af131e008c4cc835f183e048c211821b18961e8a038c94d0a2626344cb833305821c7404784310c7e172c51385170a2a242448188f7132a1b3c3f88b1d09ba0f9464883ef1342210c23080710726000c0224a2f83720e4a32dcc831325061e0c3865a902b08340cc8137145d05be1fd810714ee086c02b816e8cb7086c53d45a79282196a191c9991262204c65683d11482130a15bc8150b4e0c8c51f40f19326250407880f50dd222dc15b423f847e1db2545c96f12d2192a542c98d010a01dc0654a7780ae0fec3af4a538736311250ec9950f1a1ed24c0c7f117050ea6140844907a90e6619f883881ff266c07f83a90731041653f8105071514be50e852e82ab263c0aa88c107b22ba220ec9990b1e26020d4c98f03ae06a44648497083928be4cd83ed01cd114e25a8453080d28b646688b1115928961128bd68fbb34c43ee8d3288371e3442e42e3810a0bc406782e301b6106c4d24a178fe224f24fbc16f02d90dfe416846b105e0dfa4f1c12119020f6440c8998939f0ccc15f85aa8a8304742a048e7916a32da472c11d01f51fee2b387fb09451f4658a8bf48f931f443e442b180b20ac42af470d931a0e9c1d484db06660334593870c91c32b3447341b9810e01a40dc415182a2263a2dec4311785017602e82b2873731ec4cc40e793361d5c5d680e70b79092e4cd824b074e0e6a43ac8e111ca27ec66d460f894e183a434c10710e9031602b833701891f7e1608bb886e70dcc1bc81528c1713fc5a3860a8ebf041c59946e593321b9443487de822f045c636462d97061e0424d875e880b18b420249c1932e232c3b249bd977a2f423efc7df133125b652c8a2d02e9259e1268bb292af06640f644418582219219dc44106752546095825913250ade15b899891bb114423c431d863a237249fc98d06662fb249ec49f157118166078c248a5722fc302407b999e1dbc664406980d201ec1734335866a14aa299c4e90a6521ce4c9865310e5231e06b88c68ccb22bc3324919933224bc57943b7876e2c5a47cc4310846248207dc0fb02f605da473ccad0ac2231a2dec10714b229dc55780690b79054601f817f02a1231e34f87ee847f08fc3bb410380ae040c43ac3fb02d9216e4c7849f0c0121564b88c748fcb20c41e08c7888cf0ffc23347df8fbe28bc3f2460d8b2e1832412cbef06f520860bb806b125119964cc89410d96305433248098c66146a402c7f109e600d43e94803984e06f23fbc5d910411e7e62d879f0b311fce2f188db114114de3f885368fdf138c29845d3931e174c3f4c8c90b2e2bf23ecc9cf07a11eb60bf898b004e171a3d2c5eb0b3505c60bf81708a03140426b478b87ae02ec1ea4157991a055a3c2c49517151d8e08384b88b73264c34e886a83232f245e38c171832043c33f85b8807b0e4c494803d03211d7e520875a89df19fc2774759950a266a39ec101189d095666b8ca904aa339234bc10f0d2d04ce4cd810707da30e40438133191d1cee2158b168e6718a44368c3e873f266c1c98613049a26641cf892f103221b4579470591b2266c129850c8def023438a466d8e3a19b2351c6a30f221e4c40c871d146624345be46a38d4626345be87910f262eec32a83d30d591b264dd86a909d228945ce46a392b2265c5ca8333159216ac390866c8d2f16640018c5b0725133641284cc82ef05d44e0817680cf019c03a81b48d1f176409c8bf48d0b04e42ec820d03dd189e46c8633114d0ebe40c83ae8c0f266c46c8ce08c07263c2e786270c0d17fe4c9893309d219aa2e0c7d9127d16f661380fd072516364c789990b2e22e41a5870f16a5147e3c88b988a3b264c21c864b127a231c3fb43af926224b2195c29305220cac465436d80960332195c1030b810c9614983ae85f70a0459542d191920bea036c06d13361a4c16881e1033206540cb8993132e232c21e8999064a206463b432583c22e5428985bd13190b46036899b0a2626c44c6406d8d1e1a14095806d089608340cc81f1122a07e4289898d132e0c94390829305020db446584fd0112200c19589970a2626344c989950dde172c168807100f9) (ReplayFast.packedGroup 6 0x20cc05a83c5131a161c3588993132a2a0c20484e90b3a04064c9899509d224cc24d8495008903ae24a872481c726543c9818c816b02d44c6819b00be263c41984510256161c358899308a20a2c4ca85ff126613a45418409058e167424d8b06805f051c01740b59326017c4c788330256114414585870d6202d407180530ffa12840c9859d09d2265205ac28b126e328a02fc0ad08a2017c05a899505160f5405d8a8308121ed44c940b593121144197828b0b55017e1ac80b5047604f44ca80eb0f9604043fc845105162ddc50f858713261ac405b805e8203114414585b6816b0a2c22885b7016a03ac3fc84610afa127c2ce40eb86b61144197828b01c611dc2d540e3865e26340478053135d02b6228832f051602b44c485aa815b038c069898d065e023c4d78053127e0f644c7828b08a22654541899312660964228832f051615fc1fa85ab126e247c23b8ca310021a4c05689ba81c70f644c78451065e0a2c2bf85ab126e26244ca8a1f19ea161c5bb8993016e1b22069c99b0856044a055cc9b15ba18f2052c44b06ae0f5204fc98d01a60db204ec38501b60ed202ec2c1132a01744cd8215013a066c04f82bf05862c543d6845510460b144c989330cae195460d84e90b7a040423b83d30e49027e160899500ba266c41182c5068e264a04ec2c3057e2c5402e899b0582208c4ca82c5013a115448d893313250276160805d1336208c4ca82c5013a0d1c4c9409d932a0afc02b87ad03d2264c3588a7f16a211f41468bf3015616dc3fc805f89d212842ce405d820e085415f82c3162a265402e8999058a0b0440c892f1362066c4c98a6b151e0fec12b805702f2017c04e817b0b0a263c42587b680bf0fec15f82c30d222c5402b821502f22654160805d133224bc40c82c5156a29ac0f281e900be0a340528af3109611ca02fc09f043e0fec12b8057067a0acc2db805f028204440b489a501c605044a682e3011e03ac67b40e38b0a038c0a48393010a2c0a3dbc8b91069017615f82c30d222c5410a83fb04ae265416082c500ae0cf43ef87ed00ba1fb43db8995058a30dc4c9405d932624cc535810702f22e8c4a68ca3011e2d4467b828d012a01723f6c19b13611f7e3db82bf05861a4458a8215132a0b0416284310fbe115460d89928fbf07940cd899312662a3a3dbc83110461f52348c107132a0b041628691058225c44ca82c51062208c239843110ba264a348c3471325129e2538bd10d222794307430f932e0cfc18789ff0afd1eb610a81e48f3f2fbc3418c03192d1a8635084de8f3b263c1ef897c8f37259c2c2477d88a2170a39bc98d165a2c14355468594fe1a12169c73705a624823b1cc971442191a3aec8c914e50bd6494884105df24a417782f517551d1e4a98b0c8e8b196445a473d8c1e325a23dc05708f5044e089899a8e6310c4210891c8e4b2b0c4ca4415882a2f4434889e50da51c1e38389948e2318f464d8a99173d1c1e374894113ae12aa0d0c8c50341068e005865911a222d40d147018ec6266a016c12700591a6667986988d5f33cc35746b599e61ad2362ccf10d5d1aee59c88748d5b2ce466e469b962621d2254cc2309511a0e6118c6c885b10b45fd465b885a2ff222dc45b17f5196622d8bfc8017116c00540f781ee1c02323c0f70e0d18f607b8bf8894f129c36245cb894e223a20ac4150d89034606980d088bf232422f403d823a00f21bec37d104904ce04681328657048419545a98e62263a082cb6d0209169e3d6898e86f70df41bd41898312265a1f7c7ed07dd147e32c865a8a07169c4ca44dd8ff6263222bc9cf132d0ffe2288950818b03144c6433b87fe0cea168c2d11331078e0f1851e850b10c462a413f8862115a010c285027e0082158c3fd0561133639184cc868706c41a144d983ae1c92257c1df0eb9125e1018a2488bf165c4b086e9128221121f2c2f9186d0e0e22a899686172ef400b8bd085e725c465c42c9866633520d0c8d10341068e65b846e8343239c237418b91c61a0a0c4c2810615046e394811a824f1054447411f92e220643a2411b89661362089c1071745005e08780170c8e1e7a073cc9d0312062c660407d88461e3424b80e7131a049c08d8c91023e04844cb8333172a04b446e89f9150a0a44149899308be0bcc31e87d703f20be41f28c011086044c03e411f834629240d088ea8237039c4cb898d092e05143c88793121e244c08f811b0e3a2da208dc90f0f221e4c08d871d09b9046e489890f0f221e4c24686b9116e046a08fc42b13361c7426e411b933626641a880e7024e1e344cb898d0666125c5ca89c507fa28ac08f825302362a141cf411f933626641a88a2b131a0ccc5f2839f023a1b5a08dc98d06661b5c025811b023e22f2093c0e7041e2632073c0e7024e266c1a889990b521e443c9848d1226243c1b088b70d7107c6129806b1819039e24b87910f26243c2d483830592123448b820d03e21aec09385a9092e066408e88150b96039a0f8c20d0d2a0474358819903e10e0e22689968593144c2d441278b5212bc24b8913121e1e343c98791172a0e0c17c89930bd620242198c91010217ac4048633192217ac46c88ad118212cc3eb8ced0e8e07dc0218999110e140c12d833f0592049c63989c08b970ff44e2438393261e4c48789170b5200743c8848d0b12))))) (q (q (q (ReplayFast.packedGroup 6 0x266c0508997131e25c41e4835f01d20e2c1e1803703ee262a08cc37307fa1f02084c37708ba0c84110859e81d3263c0ff82c1133610ac129870501d2048c3e0407f932a194c4cb869f0bfe266c4c6821b011e2c0c0e581c7066610ac5d28c1f156e1e8c03f8ce681ab26344cd821b0e1a023c19980c9131e10ac08380a102c2339c4f0848b021206341fc83dd0232071406a43a789b21042133ca8104cd0cee417846b0c6618d20b3c99b133217746c28ccf1b6e1aec0cf84d50b6a27420b0c98d06661464499899b0ca62a3c05081610c26012c0b34229998a335c594416782ce28ac1c941658ede26fa04cc9950162194c34f8971013208a40b28bd90bd20be43fb81390b0601643f8820d020e05b43da802284d705f40c0832f058207fc19d826b05e20bba1b9c99b049a0e9c2c240e99336041c4f08613131e2eb407f85f707f2008c1b9817f02fa24a40748c0c8a03266c07988c10fca2b6451544979832125c60b4165932e016409d41619336194c49980a1151e184c28083c314c21c340b281610eb114064c683330116175c0c6816514551396464899b0eba15341d5834f169113563b782fc875f194c1d7422b92821a742cb85b9135a08aa266ccbb0f561c2435741118ab223cc08844ad82221562254c8b9095104f61f683610279117e26184ff1352236444685ac845725e422f4229845608a434a44a98d3a1764306448189fe1c6223ec4e10f1e0e5a09ec1210279089e4cb82270a26016419142278ca6089a11bc1bb16b9089e4ca87f1046e089a20ec9810dba2c72200c01d132a1fc411b86530fe2089e274869f044e24cc03e871b160d0d0633d85910c9902c602c80b10a260c8c4cb42d3929a2f6a11ac96104690b264c682150199031e499878d0f5d02c606380b108a2265a058c99509d2266c169869f0162194c49982c9096625c434a855b05561552164c99700b20c8a11ac999102e1072058c0c7132a266c02c88d90e3a06644cb82350276286448a898f0c2e287c05884ac846b1a7c3f88b4b00fa040209dc2c91319031e4ca899b0e3a0a34063844d132d031e0cc84a9122a26544cd88d90e3a265c1a08481132a266c46c871d0d3e0b4c3f8823700b213340638a19027625fc2c484ac818f1a7c37d87f116961f4c348871d11b208d4413858908fa28e427c896f116209b43a68777188e0cfc49c80c68683108c16088231472194c4998971075222c44028096851b208c4b8847d09ca097a11ac69f099a10043f887d30fae1a4427484d5046a322c0488939135e14fc19f85790aee0d044b7828c8953266c2d1898e89030664254891505a612044c744a9932a266c46c871d104628e4329893312e20ea4458880514e11206329897112e9001e0e0800686db01043cf4323931a0ccc1b6420384060c8a1d7c971075d100e11188c686db263410d8a928427300c109412793361bec46c883f057611fa078c0f101d9005e5968415131a2c1462681270e8a08cc54c898f173e18f400b4233993608ca169c68701310ad64cd850109020ad42d742ad8e3a2152139c273084d08f646c8581115903064ca878d018108d615684d5175108ce6018c0b0a6612a205accc30169089e499866a827712cc09d421399360db20a7c23d0466180204cc9950a3a18542a4854f0a7628a435b86bf029e25c44cb869f00b213a411a87f105661f4c5048099044e12844c7821305a6265c226814e85a72d342a1855b104629543c885e903ee11440a68507118223344ed82d30e5a100a109ca2909d21fc404c898f0426266c08389f707fa0fb42de451d932e016419e4113933610ac08944038ab6100c2e0858907a110e608383fb13ed053e0a7899484fb263c2cb827c867b2634199808f135d053e34f84e90afe19cc35f8a290a761fc415985310132089c250814f09d21ba445b87f10e3a15f421c8760829f26644c7814f131e242c4cb414f92e22954411855b023a07dc0a7871d11820f6419e44398d3e147421c457d8afa2cfa28eca8b0a391a464b482348d130a2c4e3467380b2265c4c68333011e26ba2bfc4e90c2a084c02c899b0fe215fc514853b0a9202644c7810713ee0ff41f685bd8e3a25c4407840f0d1222822bfc0590426265c4c68333152505ae32785550c6605aa05ac6ad01690ace3f882b28afb26544cb828115ce10243e9455b85f22d322a1c7931699005e6018c0b13fa12a400b853397de325a23ec8d916e508de11b82330565029e04381cb00ce029a239c73913390c8e1128322883f25cc66943c190620f0446086b887eb23042a143bf84362a7a1d4c64300fa24921b6cc0b0f3d03060608994867b17a445143078d3e0efa171c98f142e1f62159c69f0a650a3646b894f0ab5087e22687ac837315bc2718526834f19cc4c6418d931a0ccc0d34179919610f20b4c9930ca612ea04bc199131a025c1078333037105263238c9715fe1b620a3c66b0aaa26dc29841418fe2188a055c98d165a2134055413d87b60ea2088cd1f083d02ee4dc80ad0d6902d617e8699015b27ec66b404d931a0cdc0264029931a023c014405f80be265a052c98d00a611f202fc99308a20a2c05a899508122a0c069805f131e208c09580ad065e194c49987b5014a11440698823016a26541458a8305820d1a052c307123602ec05240b588a2017c4c7812b0516) (q (ReplayFast.packedGroup 6 0x263404f808f01dd007600e827d00ea014424f800300da0fb400e865300a225c425489750306184450840759336168c028c0030102263c03a8051003a265c45b8c3901a2242c63f899507a60a4c37489e3073625c412f40d180860072040c98f0266020400e8075132e000c14086c706d61a7c4b888131262194c03680510b6e26543fc87d30bfe0ea41bb80d0810304cc00e88131262265c4c7807500a2000c0df800300ea00740408aab172a0bca0dfc1bf122a065c0ca899511961ba436785b70ff207fc446871f0c5e153453187930c4507fe028801d1262204c4ca86e9098601d42db899703fe2e5445b84fa83ff01d42db87f900a200744988813132a1ba4261825509ce19c41538872837f00744098931000601b402881ff040606fc44686e511c2035c39783070c5d06fe02881ff040600744098931000606fc3f88994837f18b43058a4108bd04ce0018075131a265c05c8333131e007460f8c7f008502e64cb829108ad01d60018451132d017e565852e80a3000c02f801d133610ac40c8b49075630e44ca894100a21ba445b88450b2e265c03a898e80bf25c400e89951282194c40983a901722654367805f00a2007448a81990a86283a05cc98f0d3a165c3ae81a91092134c072405f92b2000a028c01d0087265425587d70c9e0be200ec0430d26000c4cb84511332144c4c680510666007402186931332000c036898f0a2a265c28980510e42145c110401d803a16aa021c003132e11444cc8653026e017c4cd8c3919ce0fb4215814d008601d44c7869d117e04cc14980470b6e176456f8907132a1c7416c80b88267000c4cc899700be266c61c804308562d241d2810713c20fb410e850b041a29fc5d38a6d064e0a8416182d5076d02e61fb849c80eb114421e829318fd010e02f804313762652021c0031332265c028899b085608342c18133008501464cd842b19ce30e44c68cef127e0c8c0478adf00a201d453f81be80bf017c4ca85a30006265c2288999026e263c1ec8915032e065446580b90b6d039649986cf17960e3a02fc69f0006266402f8653026e265449989bb09d21fc43e9898f191a09041ec88d90e3a297c163800504461dec40380e4855b1094222428d811611ea0a6c3d705f503964c7898d029a085407280dd18a20e4a06ec98d010a0374064421d843a0f32136c98d04361c32115c86b16ae08aa135ccbb199e1dbc29140b994aa02e212ac9970eca2364534407b998601ea039c7830f0201cc63e423d893e1a7c27487d70d9e2f9c28f838e8443176445f823c81df2adc58140ed8716155c07780ec8423095c20541ff8a26084420141c59a3e07120e3c17f05de09220e2c883015a34a205acd1f11e234a468480b4815b1b1405686ae831b1fc420e824082d72dc407941679806333c68f8213192e330c12a8cd70d5e34a44414161931a023c19987cc82af305c60c84970cfe1f6a0a9c4ff13960f420a6c98d0096037c164411996862d044b985751929043602585c681d3333c0cf84d4803b026c4ca4003800600744ca80710a2603a441189710ca624cc1d4871d13222012074c003003a01c44b8820d0b06265c074898f023a03ec0868b3f003904364cc8b8f14aa054c38e817f04d60a32074c8d9104625c438e8a34803b000c0898999023e263c4cd810707f610ac12b85850ca625c44ca8997003a03a44c68ad30b060474086820d104103a616082c512210076215825700ba2bba001c9710006208c493801c81a326642b085630ace15944b0866481370b041628b4c812f1dcc41f883b057609b200ec71d0006208c4b88653132a24cc1d48945129213a404d869f18120a3400e8097132222ec665409792e2000c4ca828d15a2194c411893311f2025c4cb409b8e3a000c4ca8997131e242c146409985ca026a001c9950006026408d80d117fe0be2068c11b0bb225c43298bd90a26127c38e8411056614d44294099813225c4068879300fe249a068c98d132e17644b8869d067a012c199808f0436047c4cc899b0856041c04c80a1093e22fc38e83a717ce2b6406480d1097101fe2ec8b1b0675009e53f89b08007000c4cc82ad132a26642f485eb05f212aa001c98f132a266c21581070ca625c403f8583023a083400180430122021c40780e90f22123401383c107ea0ff44b64027974201fc2c18bb5132a000c021808f165a2c64582898f15321a7c329811d0a26083404380e906fa0244407807d1bc22c9415186590c1e326c3c4800b11a208cc2628d4509d224cc684899b0856041c68f802713560dcc0b383fd02d5009e329869f041a263c52a84e9126624a40ab85c709be074c2ff8027156e31ba074c995133610ac08380a112da008c37584648087194c289869f041a263c08e89950b0613a4499899b0e2a2c0c0e9871b0bfe169c55b800501ae14c2001c97100fe194c4c7811d132a266c2158107000602440468087101e010c3c8848d03ee1c742078501114203a452b40038ca601fc4b8869f041a263c08e8995133610ac08380030f221e4c2468b0303ee17fc00c8ab7081e0462001c6530d3e08344ca84e91266266c0508ce716061c6c2ff8ab700061fc458340e987fa0dca021c98f133610ac083897101421e9c673892901d220bc4168433091a010c0fb898b07861c143ac8a6107ea008c1bc814c81d3) (ReplayFast.packedGroup 6 0x266c083820d07f62acc52c81d682eb05d41c542b78c6628d41fe88e316be309a159cb9f164a002c65d84c10ede333c47485b511da2dd44c78db70aba08745da8c63048e133c65b826b1495081e3cc8797188a2bb20fac1f5040d0ac60ca8bf4855f04d44ef810b05530aa458a42ad998602d40e281ae85530234215810714fe06ca148c71d131e22fc09c8137052217820e5ccbb1a3e01cc66182370176071409981ca8457047c11542a18202101a148c8d9133604d44ef8705162a29fc046871484fb2e7c4c786d3165e09b627b837e84bf097c226899684bf013412f898f03ee255a019c9050065097e026825f117e06645f88997089a208c347809a830b01cc23440a1814230aa0bacb0916b103f607e818502e9089e11384a684c71ac40fb89d884bf01344cb844d133606641068bf10d1e14f440881350af60da438e88bf0e0a178212acdb70e05092e6d7870a848f300c3a2830b0c0908f638e8a0a846f1dbc36242358ede26e2030c24700c108b64778795039712fc0e541bf823e06fa115c183080d089e51089bc84431054510802c843b24140d4419d9b12051c09e8aa7023e067210dc1010969080e48281410bba36520ffcaa90e06362455341e39b1204f20ebca7f0e01074e667876f11d1073e0998d2716ea04840e5c8fd099e047c63181bf880e36bc0c141b7949606be5ba84cf035723f463181a9823e36bc0cec4b503071c0c080414d90ce36b20a3c4c711fd050e2638da082832d5447f413d96aa368209dcd2b1a7d04ce69488f0824334a469f400b8016234208fcde1110904566f08888820337840a140f78ff2115440640e581ca264a04cc9ef013100360068a8881e3284c080403d807a263a077c429043903b61f482ac81a30d044c940c588fa2652061c1411329028603680f680f7075c0f1406d894e18f2026c04d00f6000c4ca878d094a1e9408a404d800601343778994809b263410d899700da26644cd810701a2028402681b701860fec06288290c52260c1ce824b035627ca06ac99b020e263410d813b0e1a1f1c3e180c98562122a050c99500f6000c3c6899b00da2664050897116f6106c329899701920352068c35d01a10386295898e81a301ec00189950f1a266c0368999014225c45bd841b131e194c064c9331336041c4c6821b132e266409d870d19ce1f1c3e1805100b2122c21383fd09c21a02054c34f013f0fb40a6400781c2001a03dc07b00061bbc4ca409b91b22ba2040c23f039e0f4203dc07b131e242c4cb407b80da2664001899500f6266c1a884a50101022650b86968103121438e89710b4a2054208407b80f6000c377899480f701ec485899680f7266c036899906a2263c45f871d0bb225c456c875704da265a016c02d17a101e64ea897a80db265c00183af1216263c036811e80e732ec03d406d932e01b40018449075d01b600183af132e242c036898d000626542528073056e174a039c003094a263c34e85970352207c068406d80060ebc00189970436027c0368325035e0d840588557011201e44cd80a914461bec46c855e80db265c039809f01020c944ca806d09fa0ccc3b240738102026c4ca8997013e1ba44a0899b07da041c21088b7087a2eb43ab8b5f04b6267c113843d116e041c1f686e904361c74064807302de0cdc02b88e3055e0c7c5c083f713d901ce2af8775112201cc61f40c9867e0b3c4544081813e265c4ca83250436000c145808108021bec03688cb09fa022403c80a911b2157a054c33f0ffe1d0c05480c88103265c148809f064a266c1f6810708422d7c040409b813e26544cb800306320a0404d8a1f133602c438e88d90df60c3c3b6409f813e0ebc00140d19336000c3c6859712821cc4272409f931e23244ca86e90b2e250404f883106ae187a04fc9950006027c15b80d0813f263c4ca85d9013d03464c785970d3a06a432888c90455027e4c788c90d3a165c121899b07da2eb412d894112ee1ba40018653135a0b64264809f10fe120204fc243135a0b641e8409b800604f41d740838b1e19a2040c21b0842041c09083ed0e8e254c0418089046e03b459d406d833a03c2030c2630c01010e0ca835512b500765da8489054a305c60c849709ea19fc25e4005948a1dd412d8bc08007000c00e800500860d3c4cc883105a21ba44ca4043800600740028361069e0d8c418898f0086265c228899518fe25c41e989991262106412f404380060074002834f00862662002c971132a000c4cd8005003a0184036899901021e4c3678a0e810326544b88b4c80db266c2d18003000a266c4ca809f0d9e00741ad8359140e01844cb84511266194c4188137131e07dc63f800d07a6261c01b82930ffa03d446c805912e2198c04d85430ab62704246822d067e213c2af4005932a13a400289990dfe266c0028003131e01b44cc899509d21a7c3eb87f10a620504281824105f209d411a4005932a02043648995131e29540408513003a000c50384e90d3e24cc3298831026e1f5c3f88c8d0b762d2c35081d3020205a42ff814705f200145ef82a912520dc40e585c50862326204fc01d00060d5c4cb8451132a20c41458a83068d02064ca899b047a265c4c68333042a000c00e8a07132a13a434f89330ca604dc4c7806d0fe2323429882410d420374494800518d501d6499871a80a3))) (q (q (ReplayFast.packedGroup 6 0x3543dd87c7058a2f34062846a817b019c05e40ff8be617c45e5870e81cb0134106801f070629f205bcd9b080e36c40c140af82fe085408640a788a210f204fc4f7096211aa028cd97133626646c285dd0355007e106899500a2007c418825f014e0834028801f1062263c1c188bf013e195c32a8a3d0d1a189a04fc997009a0e0c04f85b7063208344ca8051003e20c44c780af026e05b40f440af917e039404d86b10272161a053c99711b224cc4c788bf0efa2cd438e88ab0bb6175434682f91539027e026820d003e0f3c390899500a220c44c788d9146a0e0c04f8051003e0f3c4c789970e4220c446c8a3507062a8c34788bf0bc1027e45f88a702721a340f486b101c901464cb825f132a24cc028801f1062263c04f825f132a007c4188051133610ac083898f069e281445f871d0d722b542ed85d50b0a0be412d8ca709062bb204fc99913861a8c370891116f6329c319804d0336195c6298a328113067c11a4051931e01444ca808907062b9402840898cda044c4cc40619332270c370858c80a301341c1899b003e01444cc835300c22f544ef8135055101864ca899b003e01444cc834f009a0e0c4c78089047a15741068107014e04e40fa858703f6018464a8a5907ce0fe46604061809a097c0448d9700a226646c2899b003e17741a78383013e347c5cf80611a8a30b468482b2814f027c68f804d1b2e01444cc8d851336007c2ee834f132a02244c7825f07062e7c0308c2d0e3a22fc11e8d4512d620c43618d090566263c32287dd0c36141416c409f80a226644cd801f069e26544c7825f0aba1c7445f893312ca25ac418878d17b61e843e387bb0f86027c449870f0eee1384233409f933610ac083820d140a0d4c1a78997070620c4574839707fa11842c2823b05ae0b7458a898314ea1d92049cccf1976312403982ac811301444cc804d132e0e0c4cd8319055e0aea030cb2517de116a028c04d132e0e0c4cd801f1062263c2cb8931117201440cd8bd50cde04e44ef86b1020e090c4ca8061132e263c026838300a22f544ca866d055e266a030c34b0fc62c2c5ad82fe80a308344c780510d462652028c089131e22e44988597009a265c1c1801f1062014409c8899112607940f480930d6226543368bcb06321c3c36d8311029e01842db877105060cfc23b880c80a302244c788b91262165c02689970706266c00f8831132a19b418c8051132e263c4ca866d063201341c182bb131e0abc33640518696014413181350cde29fc55180af06110226498801f1062263c45c8597108a1ba44ca401f803e2664498898f0b2e2c7c374899480a3098c0f4401f803e265a023cdb703950096385810108a5007e148898f009a007c012877d05622fd42c381971502299c2db8477016e2dda01cc45508a230dc04f88a2804b1f5400fc25f132a24cc01c804d0522263c00f88230efa1b3c46c8bd505622fd42c381970d62039446585b702da2cd448f87930e1d007e0268291131e266c215801f0a8a15740fa8c3909320fb45a4829301de0c742db401f976a266c083842b0bba339c6cb820d00721c744ca898f117e0a446a280ff14ba20b4417802508a2111c21f8db7003e263c2068ccf197601346168b9f164a08345f7845b048e32dc6248c03020e10ac3b7800b098223a438e825f0cda361449985db0e1e2eec17c84e114d6109c02880a7154226f45fb8c0b008e1c743e187c71296192c55f404783960224615401f86722b6400f82c514b20c5404383a2804b097c07f882d14ba35140268c2d131e0a441068bef133610ac08389e10bba00e438e8995126622fc0fa82b117ea161c0cb86b103f600941fc83ed15b233043878bcb1a1217b45e4804682db22fc3588933120e154c11e871d12d622740fe873f093a109c2aa826f0cea19f42c58c350b7d039636788230e3a24cc45f8c09013625ac4b285db0baa1c3c07284e10bde109c32589f4814f019403580a6803f11444cd81070856083438e88bf06722b6438282c502da29643808a7f00ca019c0e8801f017903fe4cd81070856083438e8995131e22fc148825f01fe114422a88a3013e0ada07fc99b0856041c4f0804d052208344ca803904be30b45ea81f505622fd42c3819703f600941fc8cc107da35144c78b9f164a2fbc22d899b0bba365c3368d85126622fc68480ff0bb6175417c8a6b0566347c3d087bb018a1c3a07fc99b08562ba40fe82c507ee056204fc5db0baa0be2012c99b02da122c3ac827114360e2c01283ca808f1dbc6678cbb173e2c9422d800b098223a42da88191b0a208c6cb8a5d131e36dc2ae8bb5137a2fdc45a8cb704d623bc5ba88fd023e101c08087031b5e318c2678a4b0f2a347c689827d06da01ca01cc2c11046266c083842b009a0a44106810b06320aec02381bb00ca019c0e88a7f007202f2023c29106320b04411899b0856041c1068995013e20b452e898f058a0ce44cd810719ce0834499810b0bb61c3c5dd84e1084e03fc0de8283008d06f61f08a7f0d0a0e2c358893501ea2f2a07fc99b08560e4c55b80ff0bea06f416d82d5154620e2164c98d0666146215bc9331336246c6538b7b033631bc3a982b6858b0ff4471896c85830a444c7804d0e3a22fc18c86c7057611544518a350bb61754286825b132a120c5dd83e4857716dc5518bf483af) (ReplayFast.packedGroup 6 0x249203cc9990dd2206445b8a5300f105fe4cb844d13a6083203cc7f11332250437488b7139a05fc3f580788477096c657421f889a264c4c786c9131a08ec09c821e818f1b8c063423b9326263c3648337042a06d428442399816045a11acbbb086e1a2a115c98f0e1e07fa111c71d1811084649e86d083ff1fa44c741fd807a360a061c99500fa030a0bfc7f1103620741c78173988a1e12027c17f009e05ca0fdc2cb059a2c5410f41f7871e18cc1de41eb81ae21dc0f541f596322cb40b2876281df0fc407741eb90e2035a031c99700c62632086ccc504520432008c1050bba0042065c8bf0e3a28d457684830dba1d9a031ca4d066e018a008cd8500222662042c98d010a2d8c06541ab931a06ac54083fb04ae1544527875a837b127c50141b5931e1fc438e81eb036a06f20f8c11d04f2015455641cf80021a2a0e4c9c907a107063918536837f265c02e8c86837b263c45f82bd05c506d62b78b2280cb10545fb8b19181630ac341849700c906a645f88230352087a0d6ca81126d06ae4c68215051906a638e8ad6802706a400980c48053347c6ca899b1b0a00a44cc41a9865e042c108419d8f1a2e32014c1c51a26133c01481ce830b116c0054183920a2a9c11540299a4e318c6d38da9120a0eec43e811f112a00a420340df815a21e40e740cd81be03320bec33704ae30f20bacb950f1a30ca0b6c0ed002905ae6228cd882cb2c6439b41059b0a26646ca899b020a2652086c237021905266ca899b1a3e36140a4899882b7325c56e8086829f21e41164149838a344c6938104823308a4689410d9a3e071409981ae81db10c4211864281b30cc4076409d931a0ccc072893f070a036404e410596ea133c6318905035e047c6d38da9096a0eec43e8101112a07fa07fc0f30f660042079cd1f016a21845ba8c69033903964c6820f1749036e597898d1632292c0908d271a2608a408c838c81ab13fc22183d0819336240a18067023e12d449d8100818b042c08240bd8e3a2b1204cc6e911921742043cb19192e18c4323814904461b42019cd8b028600cc30e8147035101ae0a381be806700cc4cd4069999e0592033c141120a18746cb40339b2e00ca032c6d10c8d01362b08530804b04546d58024807b1774590402983fe040200fc08f076a0cb45b7802901b60e12008c8ef15522dd40ce4007932e001c01e825f0022266440c893101ca0134106801f03ee047462c81ef105224b44908a7f0862021c00a4007803e01344cb8833132e00f4072825f002226644988819003e31644968087124210c4026811d1736265461b8b95088e10fc10681f703de001c03288b706de1c74324899b0c82163c1fe8af907ca06041e982f118e229fa01ec01f009a04744cb80111332097c4ca8b9b18b2206461b86a301ca24c44908431106608340fb899910321c7445b89191822324c3748c0907fa312c379899b072621b4083879a806f196c45a4011932e0394026820d003e07dc08e825f1736316441981ef087e111c0ca8037104600444148a7f00020cbc23b824f132a24cc1698c3711f20ba43c9801517ca0bbc0d68177003311643e24011806e004403289948023342400f825f18b200dc41189951a8a013408e8b9b186e1e443c98b9505a6347c072893311f22bac5c788d9199e08340fb81ef032e06544198db717de2a6461685c30ede1c745f58cbd17420064079803d181236145da82a3070a2a4450088bb085a068445a88e9196e16d44768b7500ce00444c380f500d2252442888870c9619da034cd9511fa047c20381010e0636bc63184cf149609ac551831902ea1d241cc8cea80cf347c0cb819514fe091411c8bb9165a1b4c10980e91496133c0a0811f080e04043818daf18c604f46ca8d891306118c0c24065803e097c62c88231a8a013408e8b9b186e1e443c98b9515d60b4c68f80e5180624cc47c82c9010e043c54b83f711b2333c4198db717de08340fb81ef185a170c3b7871d17d632f46c28bb5054610b40d08bf7116a23a46058cb71856067c4dc88ed16ea34240748a4b099e01940a0811f080e04043818daf18c636540838b0300ce041c0f8406780d601a453f809906061bb2032cda9108e14e201bc11300ce266c2158107009a083400f81f7023a07bc0cb81951736031400380bd1062032423b8301006e019205ec01f009a07dc10680c5000e021c4ca871d00ce266c2158107023a07bc0cb8b9b088e10fc4198c5901ca30dc5ca87930f222da457680c9130600dc4c5818105e230341738389064e2e140e481b480cb019405e400782fa001a064c99b0856041c4f08087088e10fc1788c0d05ce096c129833f064e0c0c0828a1b01922572062c9951266266c2158107009a083400f81f7023a07bc41980e501aa265438e8067133610ac083804d041a007c0fb811d03de065c5cd8447087e20cc62c80e5186e2e543c9879115da03144c18037131624a4177824d06e60ba40ad830315b50356418882d19ce0b1449480d501fe0ce206ac019131618a401b8a6114fd0316162816b1579019e4cd842b020e007c12f8c59009a04745cd80e5041a1c74062808705921ffc4ca89330f1a24b4535806b00ce06d441887c7038207244f08abf178a1e0c193834c818b1c744cd842b020e007c12f8c5901ca083408e899512661e344968a6b1062)) (q (ReplayFast.packedGroup 6 0x6c411899b02d626c44c6416b82d6001400d882303ae20646c28a5d185a32ec58c85cb176a089c32c800b0982025c667876f11d235144cb81ff153211445f78db7116a2fdc65b8c49026a0db43078ba10d9226520b5c98f0d9226520a7c329110d03de27484da812f006c41188310fa9006e4cb801b012e0e0c22888e30f82177c2f280f6827b300c58c84a7165a3134036823881fb265c228838311c61f042ef85e501ef265427487f10c760f92065c4b109d21fc431d845107060f940ef820111c632f204bca47003615744c7811d17e9007646d852102d5006e4cb813d02ee265c09e845100361c74002838301ee03f40eb811d041a07bc35880970ede30b465d8b190b962ed411386590016130466788e9132e2fbc45a8cb7189226e45fb8a99023a114438e8db7070635142ee8107029e0db4039801d0d62265c4ca84e90fe21e343d08c370b3a12545dd401d846e2cbc0dc8bef1532114438e8383132213cc6168cbb1632344c68a8d0b12661e340658c6518062e844a589470fea00720dcc13909ae1bec46c83230f7e27a204bc99b129a135c11186fb11b2146c23f87970f320ad4182822f012d05de4c780cb1329053e5da8b19038d04e66cb8d85132a1ecc116401b932e04f42288005070603dc0eb8139027a001407b80fd03ae047410681ef00e2265c358845107062c140dc8c2d19762c642e58bb5044e196400584c1132e2fbc45a8cb70d36083454c811d08a236dc1c18d850bba05bc0838b2d02ca05dc016801b0296330c5d086ad01760e3431c84cd029e135c3c68994829f35146cb814e8273263c25788bf0b86081c4cd8c1b08620834083842f0376086409c86b88433266c1fd8a59184e18a45c441b99336135c3cb894d09ee1c7423f81270ffe1bec46c851b060a1de415a8511030d04f64cb820d027a263c45f81b9027a263c3648994837326341e28c5d0272026c4cd81070e2d04f610689d281ef265c07b8219185a32ec58c85cb176a089c32c800b098206e43b78ccf11d208344cb80f708a236dc002838301fa36146a281d7023a2a640f78bef17ee22d465b8c49137208cc3be8ba10c1e0db46618073016a07145ba84cf046a2ed40028b190bba050408f840702021c0c6d7813d1b1212b44798c03136226345968b05054908d66ca81cb18c6369c6d48183077221ec6c48697095a23cc601885e846732ec6678b190b962ed41138659116a32dc6248bf71532002c260876f11d21c744cd8135020e071c1b64219931e2654065c8bf093e1c7422883830fe2032c32b8038838f183c0b28ba1117e052c56a8b36837326540eb899701ee10fc223800502261df44c781b9185a2c645f78ba1041a04740f786b100e22c142288db7070603f46a284e90fe21674601849b092a00a4596805d070624cc3f884e90c762bac07685ff050a337c4618bd6805336142e58bb5044e196445a860f1532326c119836d1976002c260869b19861ab405d80b516ea0a9431c84cd1a1200a20dcc20d11ca04741978107008610ac559817708ee30ec0e341359336365c2ee81ca81ef07fc4c788bf093e1aa44cb871d01ee07fc4c786c9132903de4c683c5066604e409a813115ae24fc15e847701ee06e410c41ff841a274a07ec99703fe0e0c22880fd0e3a331a07ec99703fe114445b838303ae072410681ef0d6219240e083fd13362be4215810706e629643a989290726263c07e859710b507b631d81ec843f177c17041ff83922fd2053c32b014d07b64ca8c050955075e4cc88190289072609c811d03fd00b60168c9b185a1e7c5218041173d06d64cd825707f61612020ca99008106460c885aa8353265c197828b0b5606465ca84aa831b0834637417f93321bf42c782f882e705cc17c4145933224c44ca84ab09d21fc437e87930b1e31140758b8a800b05144b880048183265406084e90fe209020acc88b02b105160a28005089e2fd408e4145932a263c0028997089e264c364898d127e1a3c10781b4818f263c4cc82d10dbe08aa058c4e909f2031a050c99508ca13a43f886e303910136271804c80fb085458a81e480df0db4315819117420282002c997132601bc001800513362534093899300de00144cd800302fe02c446c871d148a1e040604005932601bc329800500ea2652002c99300de000c0bf871d0d3e265406180c109d21fc43eb807d126626643c0818d025e0d44002882f048503862988511046901be070844d132605144c786a9132a13a43f8807d12661b245ce83970c42263451b827502720e442d4806f127d05160a2898d132603c2060c9950fe20302070c44d148e0382093c99b1046049a078c44d132a13a43f8807d0d92263c0f686b101e216720c3c77b09fe035c3f740e1841a11344c9871d03ae0384226821e81c326340a28a37131e04e454681a9117e03844528ca113360ff42108107030e12e210fc20d132a1b244e9898e83af1c742268999177e31d2061c99509d2030a020cbef008102be08e80ae83831c742a5417f932626543f8817f0d3e1f5c0e0817f1326265410f899700061bbc4cd83510842194c499807d0d3e1fc42748a1d06ce075c2c1898d16221c6c07884130a11075e08e81d6843f264c4ca807d095626620e0c98f093e0fac4c7849f095e22fc0e0838e82ff265c0bf8995043d090e1cb863b0f62) (ReplayFast.packedGroup 6 0x2a6400a876f199e30b465d8b190b962ed41138659001613044748bef116a32dc62489b917ee347c4c68b2d02ca1b241b68045198601cc05a88f3099a071468a84ad099e349c268802513261b245d08b051a8a005446c871d17de1fc43b78ccf19762c644e6803302ae300c21a40259332361408285dd1a1203fa00dc995000a066c4c9802b132e065c0ca89e7126613a43f888cb003611e4546891f058e258c0ac401b800a06540cb8993132a265c465802b1a8a2a6400a876f199e30b465d8b190b962ed41138659001613044748bef116a32dc62489b917ee347c4c68b2d02ca2c14364836d174201146618073016a23cc0e284ad099e13440128cbb002a333c6168b190b962ed41138659000a2fbc45a8cb718922a645fb816506da330c03981c50ede002c26088e9137202d44ca89930056351426784d1132e2634364804511e612b45d08b05165a06540cb88cb11b21c7468f87f10c3a27340ab8c03086a132c6c5801b0286360c6d7843d005d00964cc8d85087a36246ca8143154e366c4828115004a12d46d38da902020ee443d870b0d2e09a460184348057365c4cd8a99023a00543b78ccf185a32ec58c85cb176a089c32c800b098223a40028bef116a32dc62489b917ee065c0ca89e71326265449987f1132e026438e899b020e10ac29288cb02f20c341f6802b13c6266405e8af302f627341fb8c7d013d02666db80b3002a1c744c989950ede333c6168cbb1632172c5da82270cb2002c26088e917de22d465b8c4913722fdc3f88099139a10ec5d0877b0c1e16646a2836d198601cc05a81c500f212b44798c5f1806325a059c9991b0a177405286c917423514307836d012502964c681610666023c39d4079899e134403c409f872609342c24079819207f404f4011899e00444cc4045931e2a645da898d160a2cb45d08c2d16322fbc1c6401b9b16050c033886f003636c46cb861d004900be5528025828e009200ac997005e00544c7849f132a264c364800503aa077422888bf0b86266c2a2898d02061c740d5402f802a264c4ca898f0d9200140cb819513ce029453f81ad132d005600286cd005e264c0358014805f264c0018015800a26544c98199126613a43f8819b002a1e3453587bb0f5100560028197032a066c4ca89971502279c197802f104602cc0028197032a264c4ca89971502279c27487f100f2032c0028993132a00540cb8195132e2a0403c84b113ce24cc27487f11506025c53280448167263404789af014a02cc53f838302d900be4c9802f0225032e24d859d14ca025a03cc0051326265400a8195132e00bc02480ca805f266440c81448053347c06f4015932a264c002819b033224cc00a878d14d610c44a6899b01a605bc1fd810704a226341ca84f706a601e200ac00513ce23945f78199032e06540178db7023a30b44ca899303362c64088899b1046265c6a2832f1806045c1c1877d15d630dc03880ed17422e5458281c100522cb402b808f0e260054067826708d9045e0028993132a00bc0888c03032e06540cc8997150235146168cbb1632172c5da82270cb2002c2608bef116a32dc34d8bf71b6e2a640df898d165a059458286c906da2e8466182a50d5a02ec3d580b5022e264c4cb832f0321045e68481488223279c472819501a610e42158257132e2b841d0883106a6051207bc7f10f2605ca017c005032a065c14480f7132e0fcc08e8451005e1a2207bc9971332264c22881a880ab2c6430786ab04222e82017c05516f200bc2c340d393ce2acc53f40b7976a263458281f48167014c04b40b18706114438e8cc681572a6439e401b9b3636c408a845302021c2c6d5814d1536218c30d8994800b006c4c980031326001400d806b8ca625c44ca893309d21f5c20d878d125a0e5c2358b1b0f72277201ec4cf013e134401e8d8300d5029e199820f01ca3184517406b9b12050c03580670c3a047c6cb80b680cb300c58c8ba1094e2fdc605898f1856045c0328277040a107a00dc01b1325027e26784d119a208741c1806a812f265c1978bb6803f2634107801e809b32ec6678b190b96129c32c860f19361e2465b8c490ede002c26088e906da330c03981cb038a369c6d484cf10f621f463186d103060e340888d88808f1fc4058401b812e006c4cb882f105a02cc02680470036025c04f898d104626c44cd404d931e15142ae80a7131e1aa44f888bf093e1c74471868b009a061c0a78602814f26345244047812e265c0238ba10a8a315c4c686c91329011e00d8823008e26c44cd404781661dbc6678c2d19762c642e584a70cb2002c26088e903ae001400d88231336025c6cb88191b0a29744c68c4d015612c43c4846b196e0f8462485dd1a8a265c6168a990082029c3cf80468167006c41181d701a501264ca89330fe213a41978823133620b4417883109621a2c2358bbb05f22b345d483e1072e1ed4048828712560d140598b6d00921f9a04bc01b1046266c0b58097131e09b44d8898c812f08340b581d7000a006c411899b0bba30b465d8b190b962ed411386590016130404b8ccf0ede23a46a2811d153207bc5f788b517ee32dc62489b902ee32ec6678c49105a20bc4118a5d103230b458c84f70d1609b42358ba10b36183c44b836d1b6e330c03980ad0272344c07b8d0a82ef26344d8899a82d7)))) (q (q (ReplayFast.packedGroup 6 0x2c68f8d971336001449888b710320724490895f15aa2f8c5ca89951a121fc4274807b132e1a8c3c98d450a0608ac5d083751532183c64d8789196e11bc0e985b5005602a46db8c111322237c3fa8025131a2b2c00d84e90ed21a9c070401b91da006a015c22b132a1fc427485030dd2072440c88b712621c741cd8a6f15e603ac1b88943146213fc4c683f71102210419a402593360e1c19982150dae30a4378839f066a260c04585e6803730b458c85cb176a089c32c8ba10c1e326c3c48cb71a3e2cb40228a43198a08a40cf81c51a260bac01e40119336001412b83fb0022066c51d86550cae3114089842b020e08343ea8999037606cc2c28ab310620724401808d018e013c1d88b870e6620f463a874b0ea21b7c32e865f04ca14a2008c99b0022266c002801b12b206a200dc9990152265a008c0110e3a001449888b7182220640e48be30ed6257c5ca89950fe213a435189971286140c4c78ad31876128424a82f712521e740bf40119332044a002c005033200444c9806b0035007e38e877f119e291200dc0111326000a008c0050332004200acbb501550046002801f00220e0c4c9819b0e3a13cc4ca87f109d224cc3c687a1125a2dec535894b128e124400d899309e6005427b868b08d6125447d805e803700544cb801a803f00441c1800503aa30b400a876f199e264c0cd8cbb1632172c4ca84e912662fbc22d8185098223a401586cf123e2e543c98959132e35146db85c3004a00bc279871d15d6236400c898f17420a8c6c2894512922ed445a8bf709222a643078cb706da31244dc8167016a12fc0198431002a21944288b2d003d00ce443877300b2069a015c005032e06544cd8997014a00ac6db80050336264c00a8011132a265c01283831a8a00bc6c2876f199e30b465d8b190b962fbc0c284c111d2116c0ca8197006615745d084a7116a32dc624813517ee24cc27487f101fa12c4416882f0d160be43108acd18061b8c6058c2e8067266c00a876f199e32ec58c85cb030a1304474845b13262ed405282270d9222d45fb898f174232dc54c860f18920db409a402f89e624cc27487f107062ad4324843b01ee237c3258082805700442288996804b26643748ab5116e206446a817e803f36540264011802a264c002819b132a13a44998011003e1e344f3899709e61c744718a6b1296251c2488a4500b212dc0d3401f9326265449984e90fe200140cd871d005e0054002819b132626544cb8011185a1dbc6678cbb1632172c00f8db70aba2e842538659001613044748025131a2cbc4f38195032e2fbc01588b5196e31244dc8d4500ca330c03980b5014a34240a4402f931e1aa45ce893d047a31aa012cc2d1632004400f855d1742129c6db8993000a066c4ca899709d21fc46a289e7032a065c5f78bf7005626646c2803318060094605802f0666023c00a84b711c61c744c9893309d21fc4002819b0e762994163866b0b3a126c0a9867f160500be6ca8a8d002a1b3c3b78ccf19762c642e5855d1742129c32c800b098223a445a8cb7189226e46a284b1096e36dc471871d132613cc49984e90fe200140cd82c70cd6167424d815702a630ac33c867512fe0a9c33e8093197e151c1c0896b07de269a012cd85133200543b78ccf19762c642e584a70cb2002c26088e9116a32dc62489b9160a347c4c98b2d005e330c03980b5038a133c3238025002a238c38e899318be305c60c849702ae19fc3c08a8d100d00ce00a876f199e30b465d8b190b96129c32c800b098223a40028bef116a32dc62489b9032e06544f38d45160a347c0088993132a24cc27487f10336266c6cb85dd012600bc04783330e762994163859d0936186c47681af14963424135402f9632129c5fb8b2d189a01ba015c71d09e61fc4663843b1032062c4b581230c9615b40f4402591e6345469381050bba3424079401f800a26544cb8011003e00140ca81971196279c0958993126613a43f886c9096200943678a8d002a12dc471871d132600140cd82c70b3a128424d81530ac203844cc83d912fa057c0ae83d50ffa1f2a012c195032e232c4f189e7126613a43f8819b133630e40bc8a7f133202f40bf8a6518422b8a00fc98d02c202e453f40119326265449984e90fe20014008898f093e1aa45ce898f03361c7445f823d04e5004608e899500221e3400a8993126613a4002819b132e13cc38e8a6b1296251c4f3849100361e34002819b132624cc535894d13360054279894b09d2251c248871d0ffe1f1c55f401b8f861f1c5d783228023264c4ca893309d21fc4002819b0022263c24f86a913d6109c2e484ff0e3a06f2008c02b1532047400a876f199e30b465d8b190b962ed4113865900161304474800517de22d465b8c4913722fdc0cb819513ce264c4ca893309d21fc40cd899709e61c746a2801b1b6e00941048587151a07e4163866b005e26646c2801f132600544ca87f1005613cc00d8933000a066c27489e7151a19ac01782c71b6e351454c876f199e30b465d8b190b962ed41138659001613044748bef116a32dc62489b917ee347c364859d1742126c307861b06da23b46618073038a02b40088d271a12344a00fcb2f02c2029402a8a7f08ee36541b684570146024c5dc8429003d00be0e0843b12d6192a012c01b1b6e26544c9802b1a8a) (q (ReplayFast.packedGroup 6 0x18fc0f080a6805300144cd80250022003c4ca8017132600f45bd8c2d180624cc274899b133217746c28db71b2e2c642e5898d165a2c141108d450e8a068c65b804b1742313409e86bb17de021c01480110096003c00b8993131a265401e8999065e1c74019802b0c82008c418825d009100a6667801b033e1fc4258802918be305c60c84970cfe2c3c28780a080533314220802880970044007855c807b26543c8800f00221e4c22c8b95000a266c21588e3007a0ccc04781751772121c12d871d114a1d243b9403d8022003c47189950f221e4c4c684b1197d00ce002874f08c900c624989b4802f265c00b800500620e0c42c84ab132500c6007803d002100be3c98ca6804b083c0478c1308560ccc4d8838700b5005e008898d002e160c4c94017802e02c40084021805e031200bc993001e26344ca8011006634244ca84e9001e26340108d45199e300c6168b05165a24bc6db80111b2e266c0028b190b9600941068221023a2e845f781a3189a04f400b815b0d7603a40cf801b0062360c085804313a600345e740338096263a006c19b007600340ae879c8063347c09980311a2608a462f8c171832125c62d810f0cfe225436a81b68063347c0998d27027600cc03c81af18be2aa454d8c5b112900864c6800f132a00440278005132a0cbc13c899b132613a4018802115061cd420486b1009900c64ca899300620042027c04b131d01361618c1d018a1b8441b83d317762ec2025c99311c6173c5be811b0bfa1aca018c98d125e1ba43f880e309d2206449786e9116e12c41cd8724804309e42c38129024a025a007c99700962654008899b00420014140804b0666266c619808f041e2624609817d00a6003c018829b03110086047842b06660014140845108f2264c499840909d21ea42f3820f18261cd465989890042299412c85ff03ce0b1c58385f504760982025c993132e26344ca804d132a012c4cc899b000a0a04228834f02561e2c14e85b6809b1b244c7404b931a00444ca8583132e114402684ab0022265440c804b0cae1e4422c88e3121a226a026c98f0049012e095800507b600444ca898d132e0a042288583126613a4026812b133600444ca898d132e11442c184e90096013c1b18bce809f266c095800507b6265c1408451158d0136204858710ae0d2435886e1097617fc5ee80f5136e1a2c296404b825611441e982f90b0e1ac41f1403d91c6192201cca99185a00e2017ca7f0ded004600880031325004600889928037333c0444011933600140178999132e042c008803d000a266c0178999132e0044085899506661b2400d403d931e0e1c013401193360014017899900220e0c4cb80a91b6e35142ee8d85185a2c642e58bb5044e19640058d97131a2cb40b28b050e221e2465b846f007a26343648994807b263c0228a99005a1aec66286ad017600f40178113133100f6667810c805b2ed4016402f80220e0c4cd8005132e10ac083820d005e06cc046803d02161f4201ec99509d2004452e8931007a00bc10680110706274a01ec98f0d52165c45c88b30cce2eec01bc5db14f100be106899509d200444cb8383133600140cd8197032a2a8c5be898f008200bc6c180c507a6299420481ec805f00446a28d09185a2c642e58bb5044e00dc65b81a3033626545be898f15322e843078c0317de2fdc605879f0d7616d468f8997041a065408e803d01d204cc5ba8ccf033e001455183831b2e01146628441038a344c2678d2718c600cc033802f1b6d01064cb8387196900f64cd81070856095c43481b501f62b82019c10d1536331411481c5021a01e46d38da915520ecc44a402f823a35144cb899b000a07cc2db8313062e00bc4cd83ed1a3e344c6938d97075a36bc08a845302021c2c6d58d9b1b122aa40738a10805f085c06c4025841a266c083842b09d224c43548597023600940d98667011a2eec00087d0804b066c147401b983e009a008c99b0022066c51d86550cae26c44c6801b1336066c4d8898d041a041c21581bb031a195c38e88bf06fe2b5456b8af9184e2bd41b9814b018d006e4c7811d15ea1ac44ca87f109d203ac2ce401180221c746678c2d1632172c5da82270cb2002c68f8d971336001400d89991b0a17746848997015236dc017898f17422a641ef860f19361e2465b846f03a616d40198333015e351401580251062186454888ed16ea23f408f840702021c0c6d78c63099e292c01c80e8804b26544cb8d970022333c00d8d85133626642ee8005015236dc38e802f1a1230b458c85cb176a089c32c800b131e2a645d0860f19361e2465b846f03a616d4019833307be047449984e912362f8c5ca8859087e111c01e871d133600144c78387066604740858995008200941fe8ad50e92105c31b4041932a24cc27487f1000a311c3a8859d0d6229fc2a0403d810a0bd414c897c807301043cf4033985a2c642e58bb5044e19644c78a991742183c64d8789196e26345968045160a290c6a2819f198a08a4014402f933600144cc8995132e24cc27487f10d5222fc5ce86c9131a0ccc10a80dd006620c4015802f0c52082c14f829710722e5454785f705aa19842ba89b2806724cc01c8859123500be4c6804b019900ae4ca87f1000a0a7414a87b5172a20e200dc0110e3a333c2798c2d1632172c5da82270cb2) (ReplayFast.packedGroup 6 0x349c01f8c85096a01640808c171832043c277804880d7014c2e581a30e8a32dc30782130d76300c68f8ccf01d2010401e8d2716ea04842678069155231a44d5886100cf1a5c01d4037823a265c5648387057e328a00ec98f023a08342d8400980ce00dc0068009003a2654499800d10461e4c653865714d6265c4c6800507062b2415f8431011e0ccc0358a7f183d01ae10781b302c60f12033c009131a04b40024041999e046201bc067131e00240208009131a26544cb80671266003441188db08aa067419980e5011e24fc107806b0f222e543c98b6b08b21ca43198bbb043e13ac57588f9133203d43898077006e0e4c0e881dd012a0552035c00d132a208c4cb845500ce329c0354041931a001442c898d132a24cc006800518ae066c0ca891f0081019e004898d025a001202ac6091331006601f80490541002602a800d132a265c00484550f221e4c00c4055932e002422a899500aa00344118ca700d500d609084cf1552078c101803f080e0404024804f1b5230c454a4009932a1fc44ca80551266003446d8005006a1b044a4800900be0cfc5ca8734806b265403380350f221e4c25885a0806b019c02a8857044a2654499800d11b613a400284f3096200cc03587510e8218ec287852f14d6159c0f58945080a00d2033c0670a1e265c4ca800d1046236c002806d0f222e5422c87350e3a2ba43a48ac080db019c287806b801a208c4ca80330d9e116404d4067932a1fc40338005132e01ac13c8a8280d7265403387930f22116400688db096e00340028acd0e3a0bb45c8815280cf26543f8806680d3078c101803f096a016e02d810080cf215c002899509d224cc1a480d70ea214ba032caa9007e3344024821a80bf208c4b589491245016e024804f0bba365454a405580aa11344cb4055932a1b244c7819913a60832008c2770442084c6168002801b266c0068005132e016c4cc89930022000c0858199041a113440887d0802300444c6899300be1a7c289899500aa030202fc00d1326265c008898d033203c202dc00d0186264a02cc37b071a331423840559326194c03a40538b96089a028cdb10229013e6d88254809b36c4385404b9b5e0452024cdaf04a9011e6c58d9a80873314356403f9b6e047a01ec5b5026500ee37c8068806f029c4c6402d8b0207da00fccb3132d006e26281d2802f263c54880e7007e1e72008c00d025a0012006c993001a01ac4c9899b003600440cd89b08023004452e8965005a263c3548017001a2654274893317b617fc4f587f10e3a127c45f8b9d0b92035409785730ae2007c2b5402d803600441c1800d14ba315c0cd89950f1a13a44998bdb0f760e5a010c3db06c603e200dc993132a00b44cd80110706263c00d800500420f7c49984e9132e04741068037001e2fd4546803b0ffa066c0ae84de80432634008800d132a29744cc848f004100e627485110d16189454683e28037266c4c68011070600344ca802d131e351400b89970f662c642e58b2d160a088432c8ba100da1e240058c2d196e13140e98c4d199e00140228039198a08a400d819f015a23bc6848d130f2a133c268803d015236dc3838050807b003438389988043266437488b700420e6c345403784fe0a0c5e7402d931a264c3648994802f005c4cc81128053001410681f1151a274c0cd8a7f17ba073a013c1f1179d00863c68a6f0fe21e1c5714017801a1c1c4c94011932e264c0148995001a005c4c7878d16f6266c0088999126600140548021020e13dc136811b004e18cc49681a5146a0e3c0cd83bf07fa000427680bf162a1d7a014c995001a005c4c7878d16f6266c0088999126600144c684f704da18cc49681a50336083408380a9036628d41fe899b020e0b7c5bf850c804f173c27b826d0e55005e013899b002226640028387002d009e0138995001a1e345bd898d09ee1ffc319802915761bd422c859b071d00a66168b190b962654006898d160a2cb411081a3004e1d1465b81d309ee1e345bd8d450ffe333c601899b002226642ee8d8509d21ecc6cb8005176a2a64054816517de00b46db801b033e00a4416846b04da1a2c2598ba1008a331422080ad045a345403484970fe2272402384f080532654006898d002226644cd8005015204743c68b7b1266306c496894b128e2bd435884f70c6613a427987a113221a2c6654027802226640894011932a0034008878d1222009c2478bba804f263c3548036802300344ca878d13362dec4888b67033626c432b848f071e18cc4a3894b131a1a2c259898d0ffe1e344998819034a066c1068107023a004457a81b313461ac404884a309ba159456588af078d00861998c1f002f042c0134011823a11445fa400f82160834010400d932e0044006898f001e1572006c00d000a266c012400d8022003c002899b002e266401489710706042c4ca8993126613a44c6803d023a010c5e7800d17e900f6471893309d2173c354803d0336274c106403d8bf612ec2f085f90e4210242ce402b82362ffc17c40298022005c4c980290b061a7c4ca86530bc6266c2158005126600f4002899b0022264c0148583131a023c19984870d3e265432985e3085600ac1a3885d00fe2c6c35286950d7a04fc2ff403d80560d1c5bd885d16361a5435e871b02d204242ff402b931a023c1998b9510b2))) (q (q (ReplayFast.packedGroup 6 0x2dc34180e9007a2ed41068ccf000a00041408009001a208c27489991b06007430e8b75008a0104693813b001e133c0f18147009612d4080824b1b562a546ca8021148e2a3467a819b07a610dc17c8024802b051c6688863002900962558992804700343f886cf0a9a1a2c07a852c802f005c4c980091266265c000800d000a0a041ff88dd123d005e4c68993000600240008005132e0a0422889e3041a00bc00b893309d21fc438e8a47151a066c2ce855501d61d5415588ac80330cbc000800504f60a0412b802106ca102a00ac04700a212d4080804d1b5600540a6401791b2003200ac1fd1b0900260048003132500260008137132e112429e40019326000400680090dde2652009c00d0dde2652004c0030003265c00489950f1a24cc0068823129a3194002801304f2005435484e9002e26340318337190e0e5c2848b010f9e0064169805f03b6066c4c2807d0002076424980310a4e08c423a85cc803306640fd4017932a1b2400a4013802a26540048997001a001441189330f1a253463280170026265a00bc017003e003441182d30caa195c319819b0f1a24cc4a686fb11b21aa427483430ffe1f24016823f07a2049c10680d118dd005e4cb8005002e04b44c64017801a25343c6893310461bec35484f70f9201843c6800d0df625343e487ff09ee24cc4118c6511b22ffc0118633024e020200ac98f0012265c009c20d001a265441189330f1a2534632801305a6066c4e940138f1a24cc0068823129a3194106811d0b61003e4c78a99174230b458c8bef00cd002e4c78a99174230b45f780668013265400688230026002c0388009001a265c411844d1266115446c811b146a1c9c5dd802b123d00260048997001a208c009800b00e20cbc002843f088e1154106899509d2263c08e88e5002e0f7c007805d011e015c55880cf0ad21fe44c7832f132a003400288d90d9e088c3e084730e9e167418d86710d6209940a887bd01da063c124400f802a361400289970012263c00581f1002e003c6ca8c2d16322ed402985cb03461d1465b8ba10c1e2a6410986bb17de0834472811d001a208c0098071160a0ae4226844708aa300c68f8d451a122654596804500860bf401e8b750032349c6428059038607344ca87f1131e265c274800d000a23641118473006616745ca86b115621ef40c08b928033347c09084cf18c6080c01f8407020201240278da71b5232c454a4015932e0034411801308aa005200bc997001a208c00984551332005645b8222801726544cb800d1046004c22a88d9001628d4394872717762ffc1f2400b801a236458c85cb00122ed4029865900161d146168cb70036333c4cb88230026113421f844708aa347c6a28d09132a00144c78ba11532183c1098bef01d200f400b89950fe2005200bc98d01b6009426784d11b2a005c04e88fd007e101c080804918c619246c240179332360c30e8c630282006200ac997001a2364411801308aa26542748005002a265c00688230026236422a8648802b361400a86b108e6167200ac997160a016c1998d1f1a122c642e58009176a014c32c800b0e8a30b465b801b1742183c4c78a99042603a401e8d4516ea001402a83df001a208c009844d00722e546018bef002a04744ca8933087e111c22a84e915ea25540a88aeb002e1c4c01a8ce91a4e317c020405b9a3e342458c85cb00122ed4029865900161d146168cb700362e84307898f1532084c074803d1a8a2dd402a899717de333c00688230026113422a8c03132a2cb402280411a4e048403384cf03c6080c01f805b080d01564cb800d11b2208c00984550c92266201cc997001a23644ca88230026113422a8ca716f618cc01985b280270014009801e803b24cc354800d1332164c1a5805501ae0074288882a803f265c4c681610072065400f401380261b244ca4039932e26340b087ad0262007a011c199041a001408588110af500762748caa802726543f88c2d163200245da898f15322e844cb8005006e01144c68b05165a265400e8bef1a8a34240118069003a26540118791185a2c640048bb500a6172c3a28cb7131e2a645d0860f0426265c0028037008a010c4c68b05165a068c35d8bef023a08346018d1f1a8a13a4684800d0c3a00e403582b911ca07c417e803d00de004c6ca8503139201b45258065001a2c6402c859911b21924480860680df001400e8023131e00dc4ca8791131a24cc274800d02fe22dc54381b1092a1b94518406980d209e454140699b0a266402985cb03461d1465b860f04261aec6018d1f199e03a4020803d1a4e2dd40908067099e01a2032c4cf09a2321447e8d2700c901b66988a97112a2d142ca406b801a18740028009006e26345828b2d185a2c645da80530b96068c3a28cb71532183c10986bb132e2fbc08e820d1806347c6a28d09132a333c0748041007a349c09084cf09a2019c0a3803f096a040402481e319a2360c6ca800f03ca2a341e9819b1809019e68f8aa918d234c469989ab10c21f840334023985a2c640048bb500a6172c3a28cb7131e2a645d0860f0426265c0028037008a010c4c68b05165a265449981a30d762fbc08e820d1806347c6a284e91a1200343da83490046312c25589991b0a01ac15c817103e2004c17e8a911b2a00f45258b75099e01a46318aa9120a) (ReplayFast.packedGroup 4 0x7a004c9950012005c1c1800512e200da004c001000a005c1c1800b04f6265c4c98003025600241ac80268013002400b89970706001400581f1003236541068c031a120ae46a28001111600344118b190b962fbc22d8b2d131a2c1411088b51326000c6168cb703422a644998d1f1332360c373801d0c3a00a45d080110d76003c4c6800d1326000400b888b12661b9c41186cb01ae2664002812b09d20f6c10f8022801f2ed40228bd311ca010c44a82fd172e292c5ba84cf11fa318c02584b50202092c6d58a951552349c642805903262b34669400b9a122c642e58bef030a116c596898d160a088445a8993000630b465b801b199e00140008009002e265c1408d45153204ac1c1893309d20f6c68f8c0301de0834506800b041a00140008017132e0a044c98003025626341c1893309d20f6c0078409151a291c2ce819b032e12842aa85f91662057c0ae87fd180d003e4c68993000a000400b888b001a208c095893309d20f6c4cc86e70d96087c06b802280172ed405b868301d200f4007843d1b2a16dc0f98409151a291c1898317076a16740cd84a10aaa17e45988ba1008a0604073804116c2292c693803b099e002c43088f50029003e68f8b190b962fbc0c2845b165a26345828221116a264c0018c2d196e006c6848c03141a)) (q (ReplayFast.packedGroup 1 0x400189950f1a24cc006894d132e29ac37784510336291a002c9930006000409b844b002614f2001c009131e264c4ca8005000600044cb84510d92) (ReplayFast.packedGroup 0 0x264c0038993000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808000400a000004000002000000000000000009000000890800004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808000400a000004000002000000000000000009000000890800004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808000400a000004000002000000000000000009000000890800004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 47, 52, 55, 59, 84, 87, 157, 182, 205, 207, 218, 235, 243] 0x808000400a000004000002000000000000000009000000890800004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 23 ≠ false
    have hv : Q7.OrbitH7.ext p d 23 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

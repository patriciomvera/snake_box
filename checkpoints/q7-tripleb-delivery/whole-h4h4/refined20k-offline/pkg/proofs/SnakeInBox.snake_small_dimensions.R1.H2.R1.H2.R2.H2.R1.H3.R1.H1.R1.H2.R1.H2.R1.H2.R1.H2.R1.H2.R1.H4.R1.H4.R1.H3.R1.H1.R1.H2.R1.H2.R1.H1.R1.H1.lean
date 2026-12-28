import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1887092ac)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b634c4d85b)) (.fork (leaf 0x2022043f841) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61b43584b) (leaf 0x12681c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1c629c51883) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023045f8a1)) (.fork (leaf 0x10615d) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a625c49883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61ec39863) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b61742d853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19a2b44688b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x110a1f)) (.fork (leaf 0x1762b45588b) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b234464889)) (.fork (leaf 0xe61ac31823) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1762744d88b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ae31c4b857)) (.fork (leaf 0xfe1dc33837) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 61 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(bitC h 45 0 2 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xb215c2a819) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19224444809) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be33c6384f)) (.fork (leaf 0xe21b43584d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0x120810))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x10f195) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1d439855) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc4782f) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0880f) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xba16c2a84d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1e63ac718c3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf15db256))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x7)) (.fork (leaf 0x17a2c45688d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21a433849) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 39, 71] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2b5)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x12622c41803) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1be3446784f)) (.fork (leaf 0x1d61ec35863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xbe16c2b81f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1aa25449815) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xc214426849) (leaf 0x19222424809)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b61ec2d853) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023846f8d1)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c234466851)) (.fork (leaf 0x1021c437831) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023f470881)) (.fork (leaf 0x1762bc5582b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1d6334658c3)) (.fork (leaf 0xde19c23827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x105145) (leaf 0x1e23bc758af)) (.fork (leaf 0x1422744d895) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e434859) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xbe15c27847)) (.fork (leaf 0x1e22c456891) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(start h 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17e2f45d89b)) (.fork (leaf 0x1b21e42c857) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ba3546685d)) (.fork (leaf 0x15623c45883) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1da1b42682d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22c454889) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19231c61847)) (.fork (leaf 0xe61ac33863) (leaf 0x121892))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1722644a889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ae34c4b857)) (.fork (leaf 0xf21dc39837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7a0d416825)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xc21742681d) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16224446889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635469893)) (.fork (leaf 0xf61dc39853) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x6a054)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3446684d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021f43d85d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62dc59893) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 93 [94, 95, 77] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 99 [100, 97, 35] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x18bf102ae)) (leaf 0x16e2cc53837)) (.fork (leaf 0x1ae15c29817) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x2022043c861) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1de344678c7)) (.fork (leaf 0xf61bc3582b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2b81f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x13a2644a893) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e61cc31853) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x18620c21803)) (.fork (leaf 0x1de2c45788f) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b617c2d853) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1e234467851)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc558a3) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b633c668cb)) (.fork (leaf 0xde19c31847) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1da3946686d)) (.fork (leaf 0x1b62744d81b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x106605262))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1722d41c835)) (.fork (leaf 0x1622bc48831) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 62 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21842c857) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1ba36c4e85d)) (.fork (leaf 0x11e23445883) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be33c4784f)) (.fork (leaf 0xda1ac2682d) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ca33462845)) (.fork (leaf 0x1021842e851) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x1b235c4b857)) (.fork (leaf 0xf21d42a835) (leaf 0x130830))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xee15c1b817)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45689d)) (.fork (leaf 0xba16c2681d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x104139) (leaf 0x1da3a4728a5)) (.fork (leaf 0x14224447889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x5b036)) (.fork (leaf 0x17a2b45282d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba3346584d)) (.fork (leaf 0xf21a433829) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1be3746d89b)) (.fork (leaf 0x102a03) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762dc59893) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2bd)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1be33c6584f)) (.fork (leaf 0x1d61ec3584b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b452825) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d6394718a3)) (.fork (leaf 0x19e2444788b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x1021c434851) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023c460881)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b633c658c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1de3ac678af)) (.fork (leaf 0x17a2744a88d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c23646a859)) (.fork (leaf 0xfa1ec3986b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xba16c2684b)) (.fork (leaf 0x16e2d459893) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x17e2ec5589b)) (.fork (leaf 0x1b21642a849) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13a2444688b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc35867) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e2b45588b) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ae31c61847)) (.fork (leaf 0xe619c31843) (leaf 0xced96242))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b22e44c889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ee37c6b897)) (.fork (leaf 0xee1cc33857) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc56891) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1ba1742a81d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x12e25449883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61dc39853) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x610a212422843084)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61b435863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1e634c59873)) (.fork (leaf 0x1422744c821) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2d452895) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [95, 85, 77] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15787e)) (leaf 0x17e2e45b897)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2022043e841) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1a233c6584f)) (.fork (leaf 0x1d61bc35863) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x18e31461883)) (.fork (leaf 0xc217c2d857) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1d239464869)) (.fork (leaf 0x1a626c49883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba3544a855)) (.fork (leaf 0x1e61ec39853) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12620c09803)) (.fork (leaf 0x1de2fc588af) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1be36c6785f)) (.fork (leaf 0x19a2744888d) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a233c64851)) (.fork (leaf 0xfe1bc3384f) (leaf 0xeadce252))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762b45582b) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d236464889)) (.fork (leaf 0xde1a433827) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xee19c2b837) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822c457891) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1822e45b839)) (.fork (leaf 0xc21642b849) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19226444809) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1b43584d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1622a453889) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ca354648c5)) (.fork (leaf 0x1021842f859) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ae2644b893) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1cc2a835) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xba16c2a81d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e63ac71863)) (.fork (leaf 0x11018f) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ae35469853)) (.fork (leaf 0xf61d439853) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x4e01c)) (.fork (leaf 0x1622b44682d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21c434867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2744681d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1101d9)) (.fork (leaf 0xf61cc3585b) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2b9)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x18622c41803) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1de3446784f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ca324628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x10413f) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e63ac728e3)) (.fork (leaf 0x10f18d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e234466851)) (.fork (leaf 0x1021c436851) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023e460881)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b63346588b)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10c145) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x17a2844e88d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e42c839) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb215422815) (leaf 0xee19c2b847)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(start h 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc21642a849) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1962ac45883) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xe21bc3584f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae33c638c3)) (.fork (leaf 0xd619c31823) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1722844c889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1be35c63897)) (.fork (leaf 0xfe1dc39867) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc568a9) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ba1742a84d) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16228448889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x79072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3344684d)) (.fork (leaf 0xf61bc3686b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1e638c69873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1be36c6989b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x18ff1862e)) (leaf 0x1ee2dc53837)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x20220438841) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1de37c688cf)) (.fork (leaf 0x1d61bc3584b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1a632c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1aa2744a893) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61cc29833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1322240c809)) (.fork (leaf 0x1de2c45782f) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x11a804))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023846f8dd)) (.fork (leaf 0x19a2744680d) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1a233464851)) (.fork (leaf 0x108a0f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762bc5588b) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19e3346588b)) (.fork (leaf 0xee19c31847) (leaf 0x123816))) (.fork (.fork (leaf 0x102145) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c6a859)) (.fork (leaf 0x106a0b) (leaf 0x107607262))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x20230440841)) (.fork (leaf 0x1622b454831) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 63 7 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1722d44c839)) (.fork (leaf 0x1b21642b849) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19623445883) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21b42682d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d22a452889) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x19e324638c3)) (.fork (leaf 0x1021842c821) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b22644b889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc39867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xc21742a84d) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1da394628a5)) (.fork (leaf 0x1a224447889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b635469853)) (.fork (leaf 0x1e61d439863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x6604c)) (.fork (leaf 0x1da2f45682d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1da374688cd)) (.fork (leaf 0x1d21a433849) (leaf 0x12589a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ba36c6989b)) (.fork (leaf 0x104a07) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x20238440861)) (.fork (leaf 0x1762dc59833) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x63e)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xb215c2a849) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13224444809) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ca354628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d638c5586b)) (.fork (leaf 0x1aa2d44a815) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1be3646b857)) (.fork (leaf 0xf21d439855) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec5683d)) (.fork (leaf 0xc21742d84d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1e6394718c3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021c428831) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x5)) (.fork (leaf 0x1da2b45588d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d636c678cb)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x124818))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646a899)) (.fork (leaf 0xfa1ec3585b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762d4598a3) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(finish h)⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xf617c2e85b) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15a2744688b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x1298a2))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762b4558a3) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b232462889)) (.fork (leaf 0x1c61cc33863) (leaf 0x122814))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1762744d893) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be35c4b857)) (.fork (leaf 0xee1cc2b837) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1622bc56831) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023045f8bd)) (.fork (leaf 0x1ba1742681d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16625449883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61cc31853) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61b43582b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14e29451883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b634c6589b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2d44a835) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x188f0a2ac)) (leaf 0x1722dc598a7)) (.fork (leaf 0x1ae1642b817) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1b632c4d85b)) (.fork (leaf 0x2022043e879) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61b43582b) (leaf 0x12689c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c62cc51883) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10815d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x10813d) (leaf 0x1f23a472869)) (.fork (leaf 0x16626c49883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3746a855)) (.fork (leaf 0xf61cc29833) (leaf 0x12e82c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11620c05803)) (.fork (leaf 0x17e2c45788f) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b61742d84b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x15a2744888d) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1a233c66851)) (.fork (leaf 0xde1ac2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d234464889)) (.fork (leaf 0xde1a433863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b62744d88b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfe1dc2b837) (leaf 0x105603262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x720dc1a833)) (.fork (leaf 0x1622bc54831) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 61 7 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 45 0 3 (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b21642b855) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15226444809) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de33c6388f)) (.fork (leaf 0xe21b43582d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca334648c5)) (.fork (leaf 0x1be17c2781f) (leaf 0x120890))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x16e2644b893) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235c63857)) (.fork (leaf 0xfa1d439835) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xae15429843) (leaf 0xea1541a815)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17a2d45689d)) (.fork (leaf 0xfa1742d855) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x10d18f) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ae35469893)) (.fork (leaf 0xf61d439863) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x87)) (.fork (leaf 0x17a2c45682d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21a433829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xb215c2a853)) (.fork (leaf 0x1762d459833) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2b7)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x14622c41803) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x1de3446788f)) (.fork (leaf 0x1d61ac3184b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1de2bc5582f) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b616c2981b) (leaf 0xb5563234))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x10e18d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e234466891)) (.fork (leaf 0x1021c436869) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023e470881)) (.fork (leaf 0x1d62bc5588b) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1d636c668cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x107145) (leaf 0x1e23bc678af)) (.fork (leaf 0x17a2844e895) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e434839) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xde19c27847)) (.fork (leaf 0x1622b448831) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(start h 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17a2ec5989b)) (.fork (leaf 0x1b21642b819) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19626c45883) (leaf 0x117e2844e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xe21bc35867) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1d22e454889) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ae33c648c7)) (.fork (leaf 0xd619c31843) (leaf 0xcd593242))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b22644a889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21dc33857) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xe615429813) (leaf 0x15a29416825)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14e8ec)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xba1542681d) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a224446889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b635c698c3)) (.fork (leaf 0xf61dc39833) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x73066)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da3746684d)) (.fork (leaf 0x104169) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1021f43d83d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15587a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x18c7112ae)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0x1ae17c2b847) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x2022043c841) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c6384f)) (.fork (leaf 0x1d61ec3786b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1c631c61883)) (.fork (leaf 0xc217c2781f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e61cc31833) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12222408809)) (.fork (leaf 0x1622bc4782f) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b617c2d84b) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x10d1df)) (.fork (leaf 0x15a2744680d) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc2782f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x2023fc778df)) (.fork (leaf 0x1d62bc558a3) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d633c668cb)) (.fork (leaf 0xde19c31827) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1da3945686d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x106e06262))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c457831) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 62 7 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f22e45b839)) (.fork (leaf 0xf21642b849) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1c23746a89d)) (.fork (leaf 0x13623445883) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1de33c4784f)) (.fork (leaf 0x1da1b43584d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x10114b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622a452889) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ca35462845)) (.fork (leaf 0x1021842c851) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x13225c4a889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1d42a835) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1ba1742d81d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x16224447889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635469893)) (.fork (leaf 0xea1cc31853) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x5d03a)) (.fork (leaf 0x17a2b44682d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21e434867) (leaf 0x12581a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ea3cc69873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be3746d85b)) (.fork (leaf 0x10317b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1b235c2c857)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2bf)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc21642b855) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x18628c41803) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x19a31461845)) (.fork (leaf 0xbe15c2781f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2744a815) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be3646b897)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e29c4782f) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11b806))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1d639471863)) (.fork (leaf 0x19e2bc4888f) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x10e1d1)) (.fork (leaf 0x1021c434831) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x20238460881)) (.fork (leaf 0x1d62ec5582b) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d633c658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1de3ac5786f)) (.fork (leaf 0x13a2544681d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1b235464859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1762cc5589b)) (.fork (leaf 0xf21642a819) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19a2444688b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac3384f) (leaf 0x129822))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d62bc568ab) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a232462889)) (.fork (leaf 0xe619c31823) (leaf 0xcf597242))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee37c6b857)) (.fork (leaf 0xee1cc33837) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17e2dc5783f)) (.fork (leaf 0xfa1742681d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x13625449883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xf61b43584b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227448821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021fc3d83f) (leaf 0x134838))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1578fe)) (leaf 0x17e2dc59837)) (.fork (leaf 0x1ae15c29847) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x2022043c871) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be344678c7)) (.fork (leaf 0xf61bc3584b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19631461883)) (.fork (leaf 0xc217c2b84f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239454869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61ec39833) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x14620c11803)) (.fork (leaf 0x17e2c45782f) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b61742d81b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1c234467851)) (.fork (leaf 0xde19c2782f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1d62b45588b) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x19e334658c3)) (.fork (leaf 0xd219c23827) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1da394668ad)) (.fork (leaf 0x1762744d81b) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e22c457891) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 62 1 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1722dc54839)) (.fork (leaf 0xc21642b819) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1922a444809) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1b43582d) (leaf 0x128820))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1722a453889) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842e859) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ea1d439835) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xae15429813) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xfa1742d84d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1da3a4728c5)) (.fork (leaf 0x12223c46889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61d439833) (leaf 0x12c828))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x5602c)) (.fork (leaf 0x1da2f4568a5) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d636c6584b)) (.fork (leaf 0xf21a433849) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ba2744681d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1be3746d8cb)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762dc598a3) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2bb)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1c23746d89d)) (.fork (leaf 0x14624c41803) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1a233c4784f)) (.fork (leaf 0xf61ac2582b) (leaf 0x12789e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x10813f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1aa2644a815) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1be3646b8c7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12f82e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xda1341680d)) (.fork (leaf 0x1de2fc578a7) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b616c2581b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1d6394718c3)) (.fork (leaf 0x15e2444788b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233448851)) (.fork (leaf 0x1021c436831) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023c470881)) (.fork (leaf 0x1d62ec558a3) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1d63346588b)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1422744681d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c23646a899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(start h 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x17e2ec5989b)) (.fork (leaf 0xf21642a849) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3746689d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc3384f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1762bc568ab) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x19e31c61847)) (.fork (leaf 0x1c61ac33863) (leaf 0xce595242))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b22844c889) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be35c63857)) (.fork (leaf 0xfe1dc39837) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xde19c17827)) (.fork (leaf 0x1822c4578ad) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17e2ec5783f)) (.fork (leaf 0xfa1742a81d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a22c448889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61dc39863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61bc3686b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1e638c59873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be36c6589b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023e440879)) (.fork (leaf 0x17a2e45a895) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2b3)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x20220430841) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1be3446788f)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c632c61883)) (.fork (leaf 0xfe17c2d857) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x15222414809)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1822f45d89d)) (.fork (leaf 0x1b616c2984b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023846f8d9)) (.fork (leaf 0x19a2b44680d) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c234466891)) (.fork (leaf 0x1021c437851) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b6334658c3)) (.fork (leaf 0xce18c23827) (leaf 0x123896))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43a869) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xba15426845)) (.fork (leaf 0x1822c456891) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(start h 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xf21642b819) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ba3546689d)) (.fork (leaf 0x13623c45883) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1b42682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722c454889) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ae324638c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x121812))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1422644a889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ae34c63857)) (.fork (leaf 0xf21dc39857) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1822fc5d8af)) (.fork (leaf 0xc21742a81d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14224446889) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61d439853) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x6704e)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0x1d21a433829) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021f43d86d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1722dc5a899)) (.fork (leaf 0xf21642b855) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15224444809) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be33c6388f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ca31461845)) (.fork (leaf 0x1be17c2b81f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d632c5586b)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xf21d439835) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xba1540e815)) (.fork (leaf 0x1de2fc5788f) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc21742d81d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1e6394718a3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ae354698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x85)) (.fork (leaf 0x17a2c4568a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x124898))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1de33c5786f)) (.fork (leaf 0x17a2744a81d) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23646a859)) (.fork (leaf 0xfe1ec3986b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762d459893) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b617c2e85b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2744688b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e2344678cd)) (.fork (leaf 0x1de1bc35867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x10ea1b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d232462889)) (.fork (leaf 0xe61ac31843) (leaf 0x122894))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1b62744d893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee35c63857)) (.fork (leaf 0xfe1dc33857) (leaf 0x131832))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4578a9) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023045f8b1)) (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a472869)) (.fork (leaf 0x16625c49883) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1e636c69893)) (.fork (leaf 0xf61cc31833) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc5388f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16629451883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1b634c6585b)) (.fork (leaf 0x2022043f879) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2da215fcb6b0d8a210a15acb6f0a860db20e5c1cb1fe10ace0e58fee8563234c47c42af8b322f142c742ad914e2dc2155c743154d0aa62d2859483973fac0e58fec854f14ec5b942a58fea1fcc0c642a38fe21fbc0c642a18e862a9a0a9c15303190a7e3d38c130f510a765b3877118261dba142c28516d10a065b2885905010a6e4538b1314e10a665b5874310890a4626c8bd509b50a3e4be818c851b2dbc1458bd306d90a2e1b88b6e85131fac5ba42858fd609d2141c59316e90a065b28a230d8a1bb213fc30b060a062a13ecb670c8e1ee43bc427596d22cbc407426f884210740c7426d947629045c04267938e099a134ca1b14262e02133c9cb032102960528b7084cb049c094818e84ab163c129c3bf077a062a052cb6508e6029407a425187660ec40c5424f86ee0df40c7424da01a4072102c2051cc1092e1028e5e8493081472e4247840a396a122c2051cb107560ea8d72848707546b8424183aa35ba11fc1d51ad908f60ea8d6a83c307846b2423b83c2358a11cc1e11ac108de0f08d5e846b07846ae41e983d2351a119c1e91a8908c60f48d42845f07a46a0422d83d234fa115c00b1a6d08a60fd8ce6844f07ec672421983f6338a10bc1fb19c108560a38cc483eb07d465a421383ea32ca0fbc1f7194d07f60fb8ca483cf325c0fe81e7191108460fe8c84841f2d7c34f406f96c201ba02acb5d00a908361dc818a84172dbc29d820985d20da2044c0890315081e0d1868f12d61a1a102ce550002395a101cb6f00ba0dc401f811c8403025c04741f994c2298c0c641ef96da0d3c01e835683db32f465f80a78d36029c5b841e99a76069c69e41e19ab2356c0edc72316d107666a48bb31a9507566b381ab1ad105263638b6a821b34a46938d01175e340a005c00b1a2e3492005c201021a07ec67481eb19b607e466581f5197605240ec81db03c207a40ea800b20364064625400b801631620eac1d518cd07a60f68c7083c307a463f41db83c2323a0ecc1d9193d05260f78cac821b07ec0f5814703ea07dc67e8cff19d633b46738cd719b233346638cb5194e04340f381db190e32246418c77029231d2086cc97021a3242100c1fb03d6051c6898d151a02340c0ff8cf919ce33646628cbd174232fa0ffcd031a0233ac5d68cec83fb07f4639819318e907f60ed8c7683f733740d48cde83d7051c0fc8cc8828f07ec0fe81eb03ce076c64c8c9b1926321c6448c8318ee051c63a41fd83ee32a20fdc1f5196d07e60fc81f703de32aa0fcc1f5197107de6508003194507d665781a3196107be0ec81eb193907660f081d9191907860f481e118f907a60f681e918dd07b60f681ef2032405c62441ef8016315a0f6c1d518c907ae0ec81e7191507660f081d918f507860f481e118d907a60f481eb202e405462341eb801631520f4c1d518c5079e0ec81db18f107660f081d918d507860f081e7202a404c62241e78016314a0f0c1d518c1076e0ec8c6903b60784808900f188107860058c4e83b7075462e41d983b2076c80990111885076e0058c5083b3317c0eacb6118b5002e5ae8c4c801300245fd800a83a300245fc800a839700245fb800a836b00245fa800a836300245f6800a800f00245e6800a800b00145c88006835700145c78006835300145c68006800700145c58006800300045c48002834f00045c38002834700045c28002832700045c1800283232d8c5af8b7c831f2d845ae8b7a831b2d7c5b18b7883172d745b08b7683132d2c00541879686002a0c2cb3b0015060e571800a83032944005417f949e002a0beca4d001505ee462800682f3230c00341779182001a0bac88d000505ce399800682df1cb4003416d8e52001a0b4c7030005059635c800682bf1acc00341558d5a001a0a9c6850005054633d8002829f19cc003414d8c6a000a0a5c633000505263158002828f18a40014145800e189c0024143800e1894002413f800e187c002413b800e187400241398006186c00041378006186400041338006185c00041318006185400041258006184c00041178006184400041138012183400541118bf60022087c5f90011042e2f980088213175400441078ab20022082c5550011040e2a9800881e30c0400240ef85fe0012076c2fd000903ae17d800481d30be400240e785ee0012072c2f30009038e1788004819f0bbc00240cd856a0002065c2ad000103261558000818f0aa400040c585420022061c29d0011030614d8008817f064c00240bd8322001205dc18f000902de0c68004816b062c00240b183120012057c187000902ae0c28004811b060c002408b83020012044c153000102160a780008107053400040818292000203fc147000101f6066800480f7032c00240798192001203bc0c7000901d6062800480e7030c002406981820012033c0bf0009018605e800480bf02ec002405b810a001201fc083000900f603f8004807701f4002403980f6001201ac079000900ce03b8004806301d4002402f80e60012016c035000100ae0198000805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x85e124821707d2390210bc0071c9d084e123821307d238fa109c0071c990846108824103ee354411c4211873a35f20fec1fd047e08dc1178d4e83fb0e746bd41ed842e0e5c0f6821303fa08441e144cf8c9613360278b648997297c38787e508c106be7a28f43035e3d0c23a8f44835f287c5b841ad835a2db40d780bb063109565ba85b904a90f9678f8f2107060f92264c1a30d161a1a047c1a3012a023a1edcb730b720f6a263caa70a922dba1c9c00107250e465b387b907210bfe5b98adb05fe137216cc1a705b113160328b6e852708ac14944c396ea2c5452e8afc8983104c5ea8414837b105c5d3841083772d9c0dd8bb1037912de5ba859717d2164a257c59716e912b62698b728957205c5b444a990262da2253c81116d112963bc8b6687db0fb45b844a3800222420e8c1d10be903e607c8b648943210c5b5449d907e2daa24bc99116e1124e4c68b70856f000415b448f931e2dc2245c90116d9121647f8b6c82af069c0ab43eb87d62dc21f7c3ef16e10fc61f88b7087eb0fd45b841b1836212ba240c1a3011d03ce0798b6481fb03f45b240f581ea2d9207bc0f716c903ee07d8b64869f0d3c5b6447d832600da1a6c34d16d911de26a8b7288df13745b9446d89b62dca235c4d916e506560d58194838307045b3446783762d9a043c003010d06de0db8b6688c706f45b341bf837e2d9a230c1a70e090dae1b58b6e86af0d5c5b6435186a22db222fc77516cd11763b78b6688a71ddc5b3445191f22db2227c1d11689112647e8b6c86e70dcc5b7436986d22dba223cb0116e900260048b4e888b2bec5ba4441908a2daa21ecb0316e910ee57f8b7488732bf45ba44378b222dd2217c1a30d0d08c64208b6a843320f45b5405189c2139c5bf404f80a2013c5b6864f16cd07de11882191a6234a4693842f043234c40868d331a2e346c68381f719d60524676442f825e2d9210ccd17043110ae71483451c4d10a65b5883f1832210a17dcb6b10b20bea0dcc1b916cd037e18e83230315037606f80dd0315109e5028c2d141510966d487bd1b55108e4eb89dd1701106e5538c2f15410f0e1e18c948433086468f43a387463f82205c3a31fbd07b60f68cc0872f0e5c668440996da012c02d8350880f3eec7de854916e510162a2853716fd0dfe766837f1d9d100e6fd88231bf90ffe78f89cd1e410ff66fd88251bf90fee51182f5140e23540c643f996da0d3c073835087ef239c18f8a0687e71f240f28191000a063a1f4ce3b045638e21f2c9d917010f8e4078b6886a70d4c5b643e196ca03d45d580f287bb14fc5b943db85d213721eccb6d06ae2e541a943d390e22da21e8cb6f060e12541b243cd939227145c043c78d321a741e2cb6501fa2e5407c436f8c8223e2157c73f0e8e0632115c87716d5089e1578b74842b0dbc5b741ff8eae1d640c641fb89ae2dca0f5c54706c507a60c9863683c31d4c3a5818c82c7058c38c8b6683b325ac4b3818c83ab04745d38122828f107c20d8b7e82033b341c78ece81c3282461b8a04801707641e281d503c207d46ab81e9044e0854005814703d607ec69b8d3903fe04046768ceb1a52349c65e8cbf01c21b445b24101998a33641158ceb1a4e0404666422b99ce33546728cfb1a1e345c6904215842a33d4115810d1a15089e115810d044e343c691800b1a710f161ce8d8083b336546c983c51b0607646c243c583ea354c11d824304670e746bf41f584660f1410c8d2303ea089c68843c59a6a086468b8d1e843307d46868d0b03fe07de0f38cf083eb079c10a8cf683cf08641e283c703ea07dc1e181e6878f07b466143c5872e334a1e1cc9100da324a003ce47000e39221e0ce85000a3a1a1dace9311ce3a521d7cf51093e3d3a1d5c3ab1f662b247d843ab96da0eac7d88acb1f650eae5b38fb10a623eca1d1cfdd06923f6a1cfcffd03a23ffa114d0050012401a113c21519f608a41cb81eb19ad0856113839f03da08521cfc39719a907b665e81ed16ca028c65f439d9aea2dac3ad8d76873739e45b982ed1ced0e6604f809b16e228745b24397999a02e4667439596da2354511863f11f10e4e171831d056d0e463218778871726245b843839e3e3c8416a89df16e108361da820c8703017c033821e86e301f403b821e86db2a8c60d8aa886cf16545ba436596de093c0c7805d05190d8e17484d286c3295c52c818c86bb1dcc5b3435996de126c1aac06506d10d2658b85a716e90d1642e827716cd0d06290852516fd0cf6429885110ae2d945b3804d01ed0cde5b3819b066b2d9c0b081cf037d0cce26084bf03150cc65b7836f17360dca197c94d12ae0642196cb71114e28644b48b1306290cae5b8898f184e2642194cb73015602fc26c4319849e0d4218ac98b16e10c3e05080f48617276c4f0819086072ad44688aa28603087c5ce822285ff0ba45b7406d80da2dba17ec7d10f9e2e02147c97f051d0bee5b5873d0fe620fa17cc7e90fce0bde467818c85eb25f44678a0685df1afc4bf8a0685a3216441f4027804a0bbc013803905a20482179c36d16dd0bc66d78dc485df126c5b742e793262dc216dc721101d0b663868704836b3f140da8fc685ab3c7c2118f2085a300a45d3803d004a0a345b942cf874a164a166cef11e0d0b2e7ad81b11eb90ace7f382b2859312c42c742c79032)) (q (ReplayFast.packedGroup 6 0x169e5b681910b4e228c0bc848a8c4f2cbc2e384168c4b1a6418a4623980a0b9a310c53d0a3d187e5b684850916193456481b8853b2d9c563871705390b9617282b688eb187c51c847516d9187e51a8b708c3b1ed438f87b08bf317e42454385870a063a30dc7b5032118666fd88271bf907f62128db283cf3c4c793410d83ce04340fe4617849a013c0f646159dae184e7558ec08c2336a43e68daa8c1f3e445438f92807303e401c80f483af36a40eb8daa8c1b3c7c2198f208c172dcc0fd8bd308d918267bb8f868c0f36a43e48daa8c0b37bc301cdd11bb118066fd88291bf90c2e78f830b1e4105060a0818e8bff2af4551415f85ce057c18a432194aa229c55a816e86370c8418d818a8bfb398c4548e648bf73d0c23c8f448beb206c2fa45f9980212122fbc461031917d64108b808be73c5c7954091812212022f8ce63058639922f7c05700a917b639a8739031917a66ec8dee82df29c40b78a788bc705cc0b684aa8bbb2db455a85d7914e053e228814f091517562d284368ba72db43248ac708a1174642c85ca81b72dc434a85a881b3036406d818a858722ac1618b708b9f2db4294804d069d17360c685c303d1172e39b88488b932d9c1fc859308cd171610c8c150941170e3a68749031917060cf818a8b7b124406a845a8b771d0439e818c8b6f19040f444bd94ca2dd425e8b728b6b295411385b916e516c60ae817102ad16b65b8868f164616a22d5c73d05b116a65b888a70ab1169e53c8a7711461c540c845a19132128a2cecb150871029e0538b6483a72d9c0e9804b037516662d2834908710c3e5b28273061d06760ce82188b2f12ec25c818a8b2b06dc5dd81b88b27073c0e9818e8b232d9c139815d0371163e5ba8b1314aa10e20d2c043034a11f223cc47914622dc22bbcbff16ca013c2ae8a1901ea15ae0508b708abf297452f818c8abb157450f847516e115765128b6c8ab7287c50c8a1d16da2d94294804d06a115665b88a19062915365b5873710a21102283cb6b0e9a1b3410c423996ca03f45cf80f6842f136428e8e0709ba081470d8217076a149c6f982391d5a138429a8e09048a3b6427282cd1c3e3bb4780822f047e3abc7628edb1dde3c0c29f8f190a8a3cac2a58f3b0aa209242ab8f6f03963dec11d8f8904523e6c15983af09e5140e7ba8f84848f3dac7a3824689d73c8c79a44e99df63c52273cefb1e1d13967698ee889c33a9c75e42459d4e3b0a11cc24504710ed612283b489bb380470b44db9c0238721cec39d1bd513666ea8dea89af37546f8423d847a3712116c22d1b4113566c48da0873708b46cd42379b12366a109c00709d63c92003c00709d23c42003c00709ce3bf2003c00709ca3baa003c00709c23b52003c00709ba3afa003c39b042608dc0038e6a87370e6c754421389aa084c26d8e2e89ab134c26c8e1889a7134426b8e0289a30e7426a8dec873b0e742698dd6873b08f42688dc6847b08041ce8db0840308b411e8d9c8347068c0098251040108b611a822d1b1500de007800d0326019413f803689e3127c52443f38f8607741f943ab968227921cfcb3f12b50b4e2a682d280e3153403840578a9a015a14ac5ed0529079e0f3850683fb079c68d81fd075634ba11ac1e7046a0e7c68e43a389e20e8a0dac1b50a05155e27885028aab3e347d045539f1e3e7a2a8cf8d1f3d153e7b88f808a973dc47bf45459e7e092a2a0cf1b1e6114fe78e8f2e8a733c6c79745379de23c2229acec91dbd14b67658ee08a4f090475942059c460812292ce25040914766fb8e0c8a2337e4707450f9b9a3782005c00b1b7914360058dba8a0f346c11a41e78a0e079c679450799de3422114cff50451090e7f9822884773fd47fc42339fe63fe20fac1f51b4908460fa8da2801707d40058da683ef08446c641f58a0e08cc121823b03ee07d46aa450784223642282c2111b1d08a67fb822883973fa40e543a39fb20e8a281cfd70745102e7ea840a89e73f4c20541b59f5e06d2278cfad03690f0e7d583c2875f3ea41e143979f4a0e5a125cf4d049509267a5824885973d2416583af1ea90b2e1658f6089d73c34274cef909cf3b9c272ced109c33aec26ec39b1d4909067398240847f39c411f42399cde08e21e0ce6d04710ed673482368737001c1da83c11cce0e6c73d43c187823a221dac3b51d2d081671b8204845f38d411742179c66085a1f4ce31042d09167168212800f136c12280071c560fa471e4007800e392a26dce1509b337fc26bcde909ab374c269cdc309a336b41cecd99047b08b46c342359a5a07f2116c3ab073a08f411a8d4d1a5608b21cec39d1af10eae68c839f99de34120f6cc8303d9093664081ec84530934114839f200508a6114900a849b09341d5839f20010eae1149008836b06d47e183ab1f7106d60da8fcc87870f0c7e083ab1f6d0f0e0da8fca872f0e5c7df83ab1f690e5e0da8fc88497092c1d78f5884970b2c7b2424984920ebc7ab424985963d8a123c247075e3d4a123c2cb1ebd0906120824707363a0a123c3c11d2109061da8e9e847f08fc120839b1d0109061e08e8e847f0ed474e4239847208fc1cd8e7e847f0f047464239876a3a6a11bc23704720e6c73e423987823a2a11bc3b51d310816102823707d2391211bc0071ca508be125822f07d2390a117c0071ca1) (ReplayFast.packedGroup 6 0x110439b8b66886b18ec5b743fb87b62dba0b8c171095905d65b283150ab215745b680490c2d03065b9853b16dd020606081750bca17642ef85690b02161c04040c58d8a1b3c34580c4828f29740a343d582ba09cc10e41e38d8a056e5118a0682b32db423985ce828f233c2d040c596ca012423980fa818722e4256408196d6030c062819f01022d9c3a88113043a21740818230818b030c0628157028e2dac1ea83fb0b89051e0ae8b6682272dac3f08851085103165b580c5022621440ac40c5810601fc5b5821f043a02ac062834504de051c0ac8b6704e6078c5b2846300962db420388d3144610d2089cb6b0fc2044c42b842882b32dac3a1823107a5030e5b580c302b21fac5b4415996d61b145b281590d0d030e5b580c3033e02045b387510206056c3f58b6882b71534220885d0439030e0ab815b16d6107406183fb16d6131c5b4415b82ba2d9a089c08300fe044a0acc08300fe2dac082885110ae044e01d81bf011a09ba082c27b0439040e4388b6881871b145b2885110ba040c36681a70d96063447186c516ca1b3c42e83c501f208e45b6855d009e226406141038cfa0992061cabd08a103060ba85e516d617642ef85690b0215d42c384fd09f613d40ac8b67020a055c20f810302260f541fd85c50d8a1b3c5b2867902b603040618b6903be08820adcb6b03aa1cdc220885d02b618bc11c4103828e040c236462f805e09ba21acaf9140d0fee4388b6887ab1fac5b4434190ba2164079804916c90afe5b5822b04d7197c2e2410582b22d9c0d38b6b00fe04140ac8b6716d61f841ea4105843e087408480ab068a031408281530d8a1b3c36686cb031a09ac15f8b6c820b0d041fd8147020a109c24f826f05e601745b743fb96da14840a3434196d62be4147874109390afe4678623028e040c176846e84d72d94290834108e619e421a80fb0092063a12dc18d0abe18ba0f7c8cf0945077e1fd8b6a82b305642948b6d0a4605740ab81db02ba2dac0a381df04d608743f083d30a9a096c0e082bf03dd143636286cf0d1603f227fc22b095507be0238b6482eb13fc0f7415982b205d2138c05d06d1096e0a381df04e20704017804716ca1b14429822304b62da443884ab15e22dcc213849f04150f565b5854d10e22da21e7cb6f042a2e6c1b941ef8ad216042c386890bca2dac0f783cf0a1a2d9c0cf83d4879f2dac0d383cf0142101c5b2468981422d94344826e85032d9432482808d2b21c4283417584de05d45b94691965e2da20acc15904dd0f565b3834507a91a2e362812916c90fee438854c87ab057401d43cf8fea2be40508b650d8a0fea0f7c5690b02161c0f7868b0a2e0f3c1ea85690b02161c3488b6d16d61a540258b6710b2101c3f58b688d2b2dac1a6805b0d2a218428684668d2b101c3f58b688d231a24137468b81422d921abc85110ae119a0f7c3cf07aa0d5c0f780ed031e1a240508b648d132dac36286890fd62da2344cb6b0d122d9c42c84288d132dac0cf815902ae02ac214885310c2088a0bac167033e055a0a9c6cd051d052e0a5817502a51a1e5b583d30e9e11020bbc48b029e05dc0c84685824e02b408f468381ea01cc07b46819b5236ac0ee81e5031d19fe0dc80b108cd19f610e80b5044119ee0ed81fa8cf304ac0968b7e8cef056c0b381568ceb03c40c7467385d62dba327c5a507d910fe2ae849f087e283a0d5c1ab0321188e2af85a08a8b2dc43118492880f2dac36284288747093432741ed83da0e8a0d7c1af0a89091e20381af048d0e5e0f68396859706bc1654505849a14121dac47507690f0623a83c089a7093402984d31c3908fe23a823e8a4f11d42934211849a08420fbc24d03ed08b6029824d045907d612681f4873b0934029839c89a3093402984d0800f014c23a824d000d0e6e029824d073519c6029824d09a6385a11ec24d00a608f2100c24d00a6080211ac24d00a608d2086c24d00a6043210bc40708ea07b40d782168a1f002c287455783da155a0dac1ed03690f0e0f683c2875f07b41d7454f880e153a2a5c4070a9509260d78248849706bc7a0824a8cdf101c7b6466d880e3dba321cb650252011c07e403b837200ec0df4391955a2acc5c0435d96ce0e4432187b906b919ae174840c8cd30de40d88b7e85db0bb45b9466781f62e4c07c466581d2063a252cb67094a0d76607835c8c4b287431246639bf6098c6fe44c78fd60a62189c4c716e50c361868313031519865ba87eb165e111232fc7eb16d119760b187170449196e7c886371f251966029824d04021094178437986f20dec5bf4657849e0b7c1b946558142028c18a465391aa194650c8a068c2f2d9407b8b9d01f50c3e5b2804d08e60c3a2fec37f1d823a8475544ef89de2dca2fdcab51551143642c80a116c9002e126850d0bf6365c2f8864f001517ee108800a8be3075c6c144079ece12f47b4424d9a92058c6a541ed880e2dba029c05303da133c126405396ce014c0f6861716ca1934126405396da093402981ec88eb17c42fe8b6c835f3d147a18475035e17ec5b6447588ea2d92327c1f703e9192e29d851e8c8b10946c2463b96e60ba431cc53b095907ae0f58b728c6f2a1c54281908c6b0b8420e81bc825f34a40978d268c67119422d46318e2a18be44c8a708c5b0194314462b94aa2c12314c04108f9))) (q (q (ReplayFast.packedGroup 6 0x2dac04d838116c9042e03b810a894f23944718110894b044410c44718e862daa227ca7f1f250fde184869b07ed10ae03b807d044101ce039807904410e0642c86ac85d71ee430d429596d6044443885c4829b10946db413580ca0a2a088c7e90fce0632085cb6b00fa042a087cb6b00f2042e11083450d59041e2158b6a81f734a409a8d2680ab05345b3873b16d201542c1856501f601d4037822281f7160c5b480550aca01bc10e4071963a113a037cb6b068a015e1188c1f093901562b285830a66160c2b28075043a042c03c8b6904b209840a68b6706e20e040d48be90ae22dac36586cd0d8a1b3c1a28b650d6a043c02a849f023e0484115806d17320a4c39b86b3052a18743f385eb02ae179c02b86ab093e2d942388191094e0faa02bc6ab0ae215942be8b7f0a32142c5b98b6f07d60bac198810708dd01562b28583070201e45f48b6b0d9e043c0d4814d00ea098412c8b69043a042c1a286b50d8a2d9436686cb16ce00643558a0f0aba03ec02787430222015424d8b6e80ab047c090822b00da00945cc84410c3a0a4c3f38b73052e0a540ab805700e217ac02a806f0bce0c241bc840506c212943dc819106e6225417584a28a670c045b286c516d5129e45788b1081d11c65b28b670f721294027864701f611c45b6448996e614cc339849f081e12b44d989b503b6129a1f5c3610b4206c42518b6d16e20b0c23983ea83630d8444e84a282232fa42c1856506e2053403c80750d56283c2ae8381021e0874085825904c20064244811f024206c4036802517320a4c14b805700e201541bc806e821f0444087811e869715747518ea114320d2c1f5438d871a2dba275c4eb048d1ad65b586cd0d962d9c5b588e3031a1f9c359cb6b0e6e21c4220414d8aca160c0a686b500ea087413986b28d6b0c04359cb650d8a2daa355c96d0d551ac607086ab874a2dc20a6c5830aca05344b686aa829b053403a822304ee2dac3a786ac829b160c2b28be9074a08741398b6904ee2d945b58b71143a281c0a68b69043a2dac13b87e9085105362148c1f0fce08c40a688e303191abe47181fe8d5b2dac118849d183e2da2355c3a516e10bde46a82f6895f2dd421b8be7095d1a9e5b381c1172e06fa352cb6b0432302c22046678cce2d9234fc21d00ea088a34ecb691bca100c6f78e0482b71b240ad469b94322db2312cb190c491a6658a8a788d2f07e447184a28d2b2d94026827301e51a462d2859a8d131c4c53846518f6a1c7c3d7463d96d21aa43f882748c3325cc4bb818c87fb25dc354842e876337ec6fe83fd10562e02182c3b1057a0c1417245a796d6063415286cb04310146095812d00a209922c0ce0b1bca37ba2b5c9690ca1148639c863d03d1131e30c8601032110264b483fb943a281a1a9cb6d06a62f3c1a8403f807a00fc079431981a2034c0c5403b8aea160401d831881b70fe406d431980fe18ec5b740db8812063a061c66d1ef500ee2c285690076131c06183fb034e2dac2ba80db02a61b34365855f06321fac5b440db898e030c06d8b6704e6046a18ccb6f160a2dcc348819f85d206f208dcb67033e09aa061cb6b16da1a24061811b0a4205745b3411b96da046c5b58689034e0a3c18c452196d6040c2e243d390aa2b0c227411b818617945b5811b0b0a15d42b4803b098e1a242c383d3162a2c4c2b5810508510f4e5b78427093e2c145b9869105d2105a08dc3d3018616142ba85810ad217945b5803b098e1a242c38ae915ea2bbc08d8b6f00fe18ea1e9c0c30b0a15a42f2803b098e1a1c17a40c38b0a15a401d80c30d0e131a061c5e516d61b2c0d386cd031a233c2c285750b0215a401d852102a61a245078a5d09462dbc06185a703b626cc4da83d307c51a263f58b688d0f28642b586308cef0bd450388d50549197e050832c87f72c4c1fd44c796d6131c3f58b688ab32f3c1f844c796ca2dac36284c6855b13b45b941578d9a1b2c0c6411b884e10a424f8157033e2d9c0898105023602841564157834e2dac0ab81db06320f4c5b4818d07c602e43548412823702840518558823304645d5811a8c63157450c83f08c5f058c53745bb8fd60a9e5978b048187169c15380c28b4f0bb40de45218d9a069c365818d0d8a2d94161889d086913f6346889d0319131e5b58b6910e21d3c10c446388262f4420842c3858622a45b6443596e20fd45cf83ee870f039c1c3818e87f72dc423980a107e10b465b585bb05a10c665b583d30a0d0ad603582b4814f1574503403b80762dac1e98b690fd61d3c10c40a38146029a135cb670a520302001c6370006063a0bac69516d5059e5398c0f14f10426001842d031d036e5b583d304d5030602681b881032db41848318807703045b586cd034e1b2c0c6808116e225a42ec85df0ad216042ba858716e600ec27e843507a604243f08b190a9a2d9c2948b6d1592233c50c889701b6157c31885a6821319dc5b586cd034e1b2c0c686c516ca1b3c5b8896900fe0f4c1808b6902121fac26380a3113a2c4c196849316da148433c842d02ea063a01dcb7316d61b340d386cb031a1b145b286cf16e225a444e8b13086a01fc0b383d308c62dac3f08b7300fe020c0b383d30a9a0fec078818f0076215c343446396d21fac1fd80f1031e09940ba80a308c5169e0a785a6898f2dac231c10507aa) (ReplayFast.packedGroup 6 0x136c1e047238d722a8a1f5cb75162a0faa1a6cbd706991aee21d8c3f0d7517ee52a85fa8e3f229c380471d96e63f8c2e38fe48b0337d42c042b5856a2dba38dc26304be063a38ccdbf1b821c4e5b587ed16d10d4e23c8b6c8097012c1be83528b83030c7c441a18342170226ec4dd07691c463858d17025e0802251c18d0c32128a381c7030e1733ac06b8cec8e1315c476241ef92e607ba383c8d111ae0632382cab514f10966127825906f10e2e5b8838b186e124a381cd1702191c065b88a1905cd1bfe4f483f689fb2dc42a284fd065505c65b9859705d205c237ec75708c11bee0b18a70835710b44ed81aa8df32d9409486ea8def108405684c08c3f0f047028e1a899b10345f1840e890b121430f84cc8deb01e40c746f396ca185c07e855d0ca91bc61378635082602b40c746258c4a2dc21e0c58307810ed62c183b4845f160c11745258b061492102c583040906ae0d5818e8d732b2435c8b6c8ddf11cc5b846ed96e60ba41ed80af09591bae5b280470471132e39084ca85f3235417c42a792ea0a9a034c41700d21032149ca5905251b9e0f983bf0166023a372c3ff1e15180e70485810806180a156c2ad09de063a371cb6910e204440c68721058d1b866d487d31b55000e27780028a5714ac5648b6c8dbf1f540ef41019d9a3b3c08083848cef19dc3f9815687bb1ec43d7806d07ba0da236ec55d1432173a36dc0050321000e15680028daf026c07f46d596e618e429d86d3815e11ba31cc63916e51ac609281330e6a1c3439086b08da3297c16c421596de0dcc5cd82148d9f2abc5688aaa8d933b341978ece8d8f2dbc2a3806b06d1042e5b2812702151b0e39084608d83234c2b546bf84f613dc55346bb96ea171422246b98a622adc5b346b796ea29542d845839c5209dc71341f58b0607d435a8d9e83eb07d46db46b59b5236ac5e08d9687533b9477183a912da2dc2358c55f0bed1ab65b5868d8e9e1a922bbc033005e0702224cb6d089215dc24540a788ca029a339ca190aba18c407483ec8a33068428c466f96ca11cc02683e08cdb0c640d1466994e6309453b442f8d1a10ba323caa9182e2a820ebcd8509aa2d9c6d98db503ae365c11b43fb83b20fea316c3a50d560fec5b8462996ce05840ee81be8c4707843d3461b859617be7938f2907fe3c2c27345e7814208722e2c3a912d22dc22dac64d08a116c64b4854a8a9f37ec12f8dfc8a972c4c21e45118a2237cc6f2443d96ea10e4610843c8497092c2a743e98496152a1e0c3e9078108461088db68b0707d46dc454f8cda153a120c66d1ef908fe11f847504823ad22bec23f1d6115c611f8eae84933cf4124454985aa2dc418587c70f8a0f9213dcb730a922dba13bc27716ce09ec4358b64852f0d8414b4295802a0a520d8c1370361159609b86228a5f12f42da451981a618b2065c0cb018e0f2c20b4197832e16c218bc7eb16d1069618b81a4834700340d14345863a0d120a6c06302990c1625c8304828f25f40a3450b8b8a2daa107c0a3041d0b161618b5d0589135628284d4846b1f6411a44cf91ca238c0c644b5914e2ad422844a7963210ea244cb2f087511c625984b503150fae3f0843887472c4c5ba439990e21fac2e8438189622dca1a5c8a716d90d1625982e485fb3cec12441d18a5e074214bc18d03c21c843eb8292852b165c17242938e1e118213ec065024108d634783fc8293125422d4025820e00943628b6a804b041c06b8025093e008400f8b6504ca02b40d940d781ae05245b241b3823e2e64090405586c20db2012c10700aa058c0d4802517622d9c5b68ac713d227dc5b586cb0d9a0d1439b827d08a61ed40c888a3091605e41b08a74835f06bc2a540258b06159402f8073020e127c02a8019046a0a542ef8b6b0d8a1b3c5b2811f0242026c11080fd04b20a4c0d98024852b2db411a8ac7020e27dc1b68a5714b2055c5b54025899e00942f78296846b160c02a8b6702ba1594039810716d61b143678b65013603f40208252820f2fa43558107140e238c5b4821796d621c4472874f094907f64698b6c829b034c0cc86288247080411e82f103ae365a083c5830aca01540838b67176201cc0ae855d0732048c50e83a516e1048e5b280f30d2a01045b6825114322dc2087c11f1736048a02fc05f00ce0882085cb6501360f12083cbe90d562dac2388b690c36086424484710c3608645b58b6917d2129c1d2829508e22dac2c185710bce216442e805507022fa42ae83e1099e058c55b845f02fa279c2b2810b069637946e88dbf1b0633b407d8d03046a07dc26a81fd1b9237646f7885b074605346e58ddd1e3e38447b986630352041c28786ab1dca3f8c79985851fa22dc477a8a1916da085c5b88a1916da160c2b2857108e22dac2f3885d10b2042c1c0855d07c21aac26789e716d2186c10c87e70fd2088412c826104c6019c5b2810f0afa177c2ec85190a160faa10bcfa3154a06247c182fd1a2e2dbc75c865906fe085a253c4a70d6112262538a0687d7127c5b783790cd20bcc03681e90b9a12241f542fd9f223e4c32d8a8305f9186e5b5887116d117ae79382cb8cde3cdc16545e796d608c424e8c1f16d10a562c1805508e20e045b5856502ba2ec40d9807316d214cc5f486ab16ca0f8407e855d0632281c00088e5052914ce42c80568703)) (q (ReplayFast.packedGroup 6 0x2d9c139826a9007280410c48018f4e1e0a3fec6010ff7198c35847f990e209dc22047f390e21d3c3f9400994822cc443c80088983157c21e4229816613020e5c1cb04511fde4698aa48fe7214c39a47a5815a048226dc4db0f4a0f023f8c2ed1346105a3f7c15f02ee0b9a0a4c0d502911fb62be8ec48fcb011c0dd47e384ee190a199c33304991f7e3ef8b728bef170c2fb47df8f0e14ec5b742c798120b1a06ec0dd02911f4e3878a70895f0d2458984ae8ef303443bc45cf96da0c442e7424381ae042a119c23304851f065b587e110a6101a3dfcb6b0fa61f32154c3a505510a9e58982a68d3b1a743a9447b8f7e1f045c043a987522fc423d443797e210da3eec10d046d1f6676d874488f70eb415441d18b4611ec0e842218b4a028411047d78dce093230dc4e90c351f4e36581570b86132a3bcc0b302411af602e8086892f3c6479543b59ba237941da43798faa1a3212cca190e02301c24b425784b2095c1bc442f8d7a10ba358c7791b51188e39086228d2f3e440018f9287272cbc3154171936629041c940138026003c0b8466d802600543364537826204dc34b452582721fbc358423f8a4a08fa102c205047d149e29285268477081429341cb839608ea119c1cb046511f623e85368fa311f4782474588fa3c0a108c2110e8907d60fa8744845f3884117473f9b6a1cfa2e3c5c716e51e3e3c78b6a8e3b1d0c38e47cd8f9a2daa250c4a116d50b3e1678b74834b06945b8404b80962db235dc6bb16e9085e4718216836304c40d845b18b622dd22b2c1310ac90a4e3eb8292806f034c01b46e781a21b9a35fc6b90d7d1b7e36f8b6a85230a445b942878cf20a1c5bf42d78e9e1f3215bc2d7056d19c613b849c812702a404943b58ce20ed23e7c161036d1f3643887d504311f2e70284da89a7058c10e43c189a60f023e3c67904710e4e1c98b688f8b0bc426b47c39432234c50741e783ce09223ddc6f904dd1e663cc878283af075c39f47479db21d1a3cccab50eae1d643838798867b0cf422047b790e21a923d9c7830f5b1b2c267463785d218da3d5c07d081d1ea624d877c8f4f239447182968f4b100c6f347a38382058c538448f8ff21fec247424184823e223d0c0ef031d13967518b6d16de3ae41bf84e48b5f16bc14147878f421e1c13d88d30f051e863a78b6a8f3f161c2b4821c8f37035c10c479986c22aa23cac8d702211e4e50c88d3140d1db6248876c88eb2dd42dc8474832b097c0ca47919c3e08ba156cf91055a3e4a250c7d510a612823c3cb730f0e151c5b7439193b2277c1c8478784f61e1c5b5874f0f062da447288e3042e1b2c1b08b6f11ca238c473874f16da2d9c13d88710222085c3c7844101ae055c5b282770e4201341ec810b0f5e1bf4127816303ba06da3c7c87102221a923c5c8e31406085a3c3c27b0d722dac3a78aa714b2295c3c18157042e2da23c2cdb30e7d1e0e5528c3d154107861b081e1154d152e5ba8a550a951dfe08485ea8efb0efc3b6477b815a10cc20742cf8b4a0b3a3bcc3f31b550a56129829503151a8e76b874689931a8c264477383ee07d43a28ddf0b02376c3b98777846e0bc23bac1f103e6062a3b9cd1702191dc6033807d08c5113624f844d141d1dbe027804d08a11db6059840c8ed71fac352421f843e2ec4110440b85e2376a1cbc2f109b106ae78f8f210c1a06aa159c39708160aca3b4cead1d8106ae4f081aa8ecf3b5c3a38efe8ecb2dbc16e8377051513ce6d48dab0d0206a4279472b9bb61caa3b1c71316d21d865b5868d90e21a32395cde50d3a37bc395475d9e2617aa3adcb1316091d4e70d83c08e9b0bc46ed8dee8127024c2404675882e01a433a42e385c60ada31bc069049d185630a8746834b229c589815e82833e4431b8f9280c7018c06981a4827b04f40a04287850e0472126c24d03151d2e4388b68806f010c01b471d8e26086238cc8a7156a2c8c53846a986fe3a82272c4e109c9014e5b587eb0d65001e02980071e160ffc2754409899e1022230c72108c110be3f4842e8d272dac3a1849c8c5b0edc31641d58cf207522eacd970ba9185675c8b6f16da3a8c1bf861485271d2c3908292885f1aa421745d587361752133c2670d260caa385c60d031e3c7c2168f208bab0bc4322812282133c7c790860d02120c2a2c1c89d062913ce3e187c9032112a66fd871b1bf911d61db822687532dd41d685d480b3009c02c4393947626d42fa84a8849b094c1c9424789e60aca109c2770939048e38c870b0245014e1d4870b0e32160c123847500a609341098f348cb31c64385865889cb0ea427244d38e161c642694537875214da166c3a9059908b6385822c873b1c2c38c839c89a31c2c38c84d0800f0ea438c870b0b06001a1cdc70b073519c638587190ce108f63858719047908063858200821b1c2c08642f18e320bc2287c7190a1d002e38c800b1b9a378a0e5c71d03950ace38e82b28e8f0ea477647458e32372a39fc7191b9111f61d48eee80b3016423e4739943a1b1450347358d8a21222e7cb6d08d2173a399cb6702c21a9c398c0bb044518de15681a90c6d1cbe0ed863a8e5b2dd411381f104a518be0b18a73187a18ba395ce071ba21362394c02f06e91c9e55b87431545030655a8b6d0d722adc0608b668e4b2c4c0508b708b1f2dd44b4858e89b7) (q (ReplayFast.packedGroup 6 0x87c5b88001018e032415d82bd16da2dbc0b38079031e126c02e83690a762dca087c017002200541268b6e80f32dbc5b5877100fa01e4033826312ea18c45b48677165e07ec06b8157021e1c8427f41fb91a6281a0e1cb6504e6011c1f0416796d619f413b827316d22d943f5840681b71b1406b8b6504e619f4321818e800715a42c385d90bbe2fcc4b482e50586031c0648259057a0ae4589800301b60c54051816716de0cc429d8b7282cf087c08c8b6e81b714a450e8a1f1432156c5b2833b04e6036c04d816701022dba0b3c1c302c21424194822281b72d94139867d043e1a5401f86f48007096417282c3057a0ae406480c7000216142ba8bf30006287c50c816712d218945b2804d16d61f8429480db0d9a035c0ab86cb0abe1c3c3a481fb09de040c10340db96d61f8458980db0ea20f5a0b3c9690c4a2d940268b130a5200040b3400396d60b9412c8b13057a032406382c30bca25a400085850aea2fcc17383cf12d20b9412c8b13057a0b0c0af82e7062a031c52f870f14e62c4c5b587e112d2297c58289a70e1e049434780010b0a15d45f981bd0866000c0fd43cf82ae282c5b7849f133a2dcc36a853b079d081e132833c81b72dac3f084290c5e0d5c06d83d70b86081c34780b9071610cc4d484108c5f2dac3f08429022609dc33f416796d61f8452a862f0a3629cc0b3869903721c3c548827702ae12721ebcb6b043221c45b443cf8c6e0cc20fdc1fb03b617da12cc2e50192031c16189690b0a15d45f98b6d101e06f41eb80e9102609642198b6f09360f3a409c2e50b0a031c407857516d617945f985870ad2032440986c516ca06f4139842b01d22dbc24d83ce90271b045b643cf96de2dcc36a853b0416063c01a83ce901f2dac00085e516da28644b4867705ca032406382c30b0a15a42ba858717e62dbc5b986d50a76039c40786cb0d9a0a9c5b4480f9416126c1b4805d133a10a40c78277015a10641eb825908550b962c28bf305c91f5e057867485cb005c00a8b6f16e6037c172463d90e218f2337c27710a2214c3378b668f6f2f5c1b542b196da229c5b68ab50561156625e864718361c5a1f7cb710ab20fba301cdd916d237d43014413803e0064056826f082501d603e807507dd1df6246868385d201a22e4cb6716ca2db402686830b911cae38185051b3e1e1439547318b861eda0a4c46502911c5e55b8aa289b7134426d469b9a2e04bc1cd468996de0dac5ee828a8b5b2dc44b585ac8d032dd414784388bf31a042128b668bc71fac22244538b8a107421a43d184de10d21e0cb65014209cc337438d9a062d9468b812f0769070e0b08731038501c650d807085e31c0c2828d9f0f0a08dc178872b1ba20f046f243178032006c00e83d082f31c4c28541478b720ba43d480de8027114c1848b6d063e239c009856b16ea0fdc4ae80e1093e150c5b982fb0b720ba43be80de823b2db4563834a80271b2c366801316e612c45ba8969023a0c5a009c453063e004c4b483df0612239c2a18b73093e01ac36686cb16da286414d8b13114e2b1c2af838d02ae059c3448261028e05e40c882ed03520dac1c2816b09de11aa009c45300260c8c3628b6516ea150c17d87d6871f126c105411d96ea2c4c2af843881c704740718264870b0e3c1c245d78bae062a071c0e30569175e3ba83190125038e07183688ba72164407448986ee122229cc2cd0a71036624683b701b116be24f849501c104661bb837d023113060cd85930399129e28c818a82e705cc16385e288a701ac2a18b7309360ba41b4425790a21c5c22941198232095a244c2dd06e5099e30782670cb50f7e47383090d36283a0bbcb6d114e2c4c1a581770c82157c344438d8bae2db2009c01316ea0f7c473831f06122db44b4856b0d9a1b2c1c68b6887bf150c24d806b06d20ba45b9438d96ea2c4c260429b958e1c3452f829a87132dd43f5848886df2dd43f084a686432db446a836e85a702dc10d42c58076037a06cc0d908d2116a11ac6cb04690a1e16982c484c317e45b6425d86720cec30b411984c209740c740138a8604641df8be7050e004c06f4287893601ac2a1836905d22dca0cbc1f1032d046603581190586150c2e985df0bca2fcc2ec881311ce0c2415f8b6d158e286424583df16ca126c37380df034e0c8450380d70b5e0a1c1b582e916e50a1e035838d07120a1a376cb730b721bb2409c49b00d6150c1b482e916e51fd643684408ba7174c2588b728ba7046411385b916e5113e2278f908813026c07e43df91ce0c242e94399899e28421a3cb730b7218ea190cb6d186e25ac0ec82f706dd0afe0f881f301bd046608c84b116e504663a18119057e1b145b285430dce037c17dcb730b72004a15fc06b09362dcc105411986420bec19082bf0d822db44b483f702310bee5b2885905f612743fa8408823301ac2a18b730b720462153c7eb0abe0a9a073c0cf01ce085208ccb730dda126c174811906ea02b4127432186422d94362839916d10c861db832116da11a42f2831f02910c8618f85e512d22b1c06a8b131432234c1908347076e123422d434785860f7c1a387ee9023214c407c6c509392036702822e9017209c36d871a901312f455045af8b3e16ba403c42b031d1c465b28d030e21201676d847c873b0ed41ce840309b90d2e1a5845084d7) (ReplayFast.packedGroup 6 0xb5e16b8b6a86f30de45b543778e3e2dc21aecb75088e30ec21c433b84162daa048c0d101210b1e5b482c70955015e02b8b6a866320a4405432d86461462194c963085d027e215809f07dd0c5600e80190bf10bce011801f0bf10b96026859085bb013c07a42d186922c5439283d481132954075402d819a00b4044403586e600d41b442c594aa0faa15ec59516cd0a8e151846084b309645b842858bc62dd2124c5ef04910a065b7863705d20dca06dc5d501b505665b38b6d0a5201342398081061219fc0ac82bd034109d601e81c084e32954076426383362d9a12cc2bd07d9093618f8b6e843f1c84230875f0f5d084e3b58b6a841f1c6c0b0821a841708c460e8218840f2adc55a8b67009a2db20dcc0d70d8a0c3a0d2cb6f0a8e01ac3db86c6830b2954393417f96ce216439b835c82f72dd44ba8389187e19820bbcb6f091a082a09ac24f0232027c10f41038e8617fa076c3490b4a111a075cab506d9039e3c2842503ad036e6cb8b671b0610943bb40938da612b2047c74316cd000e5b580030fd62da201dcb6d16de039c1bb83d880072dbc24d8b6b00062d9c39b85850ad215d42c38093011e110413b803b015a10ac20c82e916e500ee5b5800316ce1cdc04985d316ca1b9c5b785850aea2fcc01d80df01d6036c0728b6f0936063c02e820b16e503ae07582e916e503ae24d81bd083202e4397828481cb2dcc17486d481b72dbc06f849b05ba03a407681350499024e5b5887116d1023e5b587e10a9901f65b88b6d14322c4c563871f034a05da03bc0a301420a02013c0270a19011601c826e80872d94239804307c1000e0018b6b16d21fac346400f831e093c16f82148007000c5b28045001e15a42c3803b01360f52022c0450dce0682022cb65000601dc0228b6d16ca00dc5b740778dce062a03ac0e7086a03b4072821480b3016c344404591a6003c2b4858716d6179402281e316ca09cc03a800f0bca2dac02281e316ca09cc00185850ad215d42c38bf3014219f402c80d70c8601dc00785e516d6078c5b280a104e6035c2c385690cfa1eea03bc631089a01f405086cb01ae1b341ea8b6f0152024c5b480db0fd60a9c21a80cf01d619ec03b407d8de22dca02cc5870ad2003c2f28b6b008a078c5b28273014219f41108585140e1a1c339807d00b101d65b8832d162628642b588a701461c04507815f0d9a1b2c10f879f02fe157c107816314e61a840bd8185075601d44f1807d085a036a03ac2a716d1011602282c300ea2dac4bf8af912fa1cc45b4407592d22dc400785850ad2161c5b2827301420884229867d00ea0162022cb6f156a15d44b48b710b0a25d424d841300762bac57c897f12fa2bd400780030ad2161c5b586fb00f22d943628a2305a201145b586c512fe25f40ff8212808b0874111808f008a02642948bbd09ea062c228848b00ca19343d182f301760e12022c07916ca087404c81a1031606e402285b481931f940c7408f8ad2161c10e869f01320b1203cc2730bcd014604e8666801f2dbc0288b71011e000c2c285750b0e126c06480a9001e01e4081841905d22dca03bc66d01722da4438827480b30994001803b031e0c64375405180b22fcc5b9853b07b603ac37682e91632081c4ba87c1011e0b0c5b587e10b0a15d42ec85df0936014412c80ad0832273403b842116d60b9c2ae874f0cce035c1eb42598936000c01d818f015201743bc4207811e000c2c2857509362dcc17487a900d200ec054c0df094d023e3e08b6480b317945b7805901522dc450e808f16c902a62f280590aba2dbc2c285690f822d9404783f50f82108401d8b6500b215745b780030b0a15a41f6809701be14640c5408f92d21b7437f83de80b32dbc2c285690aea161c047896912ea25f45b8849b082600ec3e08b65086a032406f8058811f023c5b5874f0f9a2da2048c0a90121023e5b586c516ca2dbc10385190006023c0c5803b034e055c36586cd0fc2096413185850aea179444e84cf0a6e283c22682ed136601a2131c0030b0a15a45b881030869023e5b586c516ca035c2c285870166023a103cb6b0bca1b145b280d716de16142c388e70612283c5b6820704c62dbc191800300f1098e13186cb0d9a1f840d381570aca26cc12c426381be19b42408b7101462c642d44259962a157c582420796de0c8c001807916de239c22685850aea10341748b7280f302b4059807883f7049c3d2410f8dbe2da2081c5870192108403c40598006161c3e08b65019206845b587e10bb2177c210841f00760c640c5804100b209bc08186cb085218bc13b85230f8d040e5b28b6b0fc2170c081854d088209dc11c867f0a4619e2064c0b30cd901e601d818a80072fcc0018017002200541268b6e80072dac03c800316e200042c285690aea17945f980c705760af45b68b15019201e4001810f16e10326064801f03f61b1406b815716ca297c1328667079606f44ba85bb16d107ee5b8842116de2dac31881bd12ea281c31c88d503b607ec31e8b6881930aec06480c716de126c5b986d50a7609c40c741fb8fc206342af870f0bed059e02783e0821f1f040508b6480f3000c5b8857517e601e404f810f018e032415d8b6f0936059c02e86d5031d059e1b4853b16e5043e00b8011002a2fcc1268b6e80f3000c2c285690aea161c2f28bf3021e))))) (q (q (q (ReplayFast.packedGroup 6 0x192e4538a190915190e6f2839687c72da443883e2898314f426045ff8e9e0862086c10d0f0a1cfc35a87dc8bab17bc6cf873f0b5236143ee450f8a0a102c2128d848417143c2ea409f96e20864118820b0e2609dc04f422d8bde08b22e9cedd0e8915f676e87d088fb3b7423e45718afa3b1a296c5710a59173e2b88ec6845f381c11745879c0e1d4a108c2111bb916061088dde83eb07d46ee44d783ea377a005c1f50015048e09184d689b3048c26c45058246376a26ac70309a912863818504821b043426a443388662dba242c5d316e90f662428b6a847b08f41ec42138e9e084a189c31316e5104e18f85fe87a712845b542ab94aa0aaa1b3cb1f07a50b160928412840b0b145ba41df86ce2dd20b6c16d16d1039e3218d031c221c0c28281f51a2e161c09780e70b9e2da410287d50f22160409181df1b09190e362885316d21f54214420996de0c1c10445d58a22175410246418e762af431fc8d3154517be08685048b03377c6ed858083af384411d85ef0016173c5b485111bba374468b810d0dbe075a2f7c1f50e0614122f6cb691bca100c2a645cf8016377c28843298d8a0ca22c3cd17025e08b2270c26501fd107620e8b66898b133c55542638026098a25ac53b0daa0a021a9ca230d8a0d7207ccb65078a0d4c07c421390e2084a1a2c3bd068910c605085a507ab07c41ea442f91ce09fc0818b6c80f301e41398161031e09942f6440589d217ba1e8c2c3114e173a1b1cb71074a0f42189c5b906c50b8e77b8b7109d210ba153cda91b560c543e48140854705bc3f741dd8d5607462e28b74829b16941b380030962166a096c7471d721382006cb690a3e0032095c4b516e1031e5b884b50ee900363898b6b0d5e133c47288d316da238c31f8b650b0e16342bd858b11ce21c42428635088227f413b80c7099e18fc5b288e7001a05342928b66801b2dac35784cf0e421c4c43884c500220034220827711c623940fc82a302c618d4469863f16ca069c5b688e702162dcc2928b670152126c3b282e906b20d9418986b9040e2a240ee40c78a4a2d9c3ba83c1009a07441718b710586031c15c8b13054e1bcc173826516e6067c096812b012610c420242598dde096231fcb690e262dac438874f0d4907760db81dd0f5d147e09b811702662dac3a781570909117e5b587430a65107620e845e86230c442f2851e8a672dac36285328703076c1a3c381068d18ee5b984710c7518f613d806d041118e637684328c6b035c10c45958922047a20bc26f031e165420b4633904e2da2317cf1f13b23c821a7c3a5069d0dbe5ba896106dd18962588aa28c033ae45b7852d0a6a1aa42b845ff91ce0c1c0758b6c835b06b40db44b588e612d2104cb6f091a08222fbc1290bdb011c07f45e7824e1b5a2f1c31901fd177e20a81bd0172171c1f145a99b2e10942d445d58c061e422e9c95d12f22dc42d2836786ce2fcc14142ef94460bba019c7e70df900be017803308cd036e06d84d88b971d641fd40cf819e063a2bcc5790999095600b801116ea12e412a45bb86120f3a280c8e70d7214041b645b7806a063a2dac67508dd065e25d8196832b073c0b081948a5b14b475c8ec4846f1c0c11b44a18d8a1282067c0cf01d2105a2d4cd9f0f0910d643885ca85cf2dc41738a1f086915e62e385c50af21aea2cac2e116e515de051865e8aeb1ef45b3456b96e2257417342fb96e6151c17d45698f4e01522b2ca2706b915366f98e088a9700d433a454594fa2a045c0453786c21c5a291c8d301d506fe55a81be85172dbc145836b04f613d21f7cb71074a16941f7451991ce1132284c7eb088d13fe127837485432adc15042ab956e0aaa24cc49916fd13d647383090f050d3e2dc869085930b245ba42bb87420edc1dd854b16e106fe10386b905762db205ac0b5017606fa1a6c05d06d50ca650e8329099e0d7215dc34d069d0ade15d82b689b712f427c8722869f1ae4103834e896b2dc405085a504b1129e5688aad154d12965b78eb9020214d21aeca091872281a066c35d16e900ae066802b031509d631f84b480b715dc146805b04e907a647281e888ff12c423f429d96ce214414e404b96da14a4184804a88c30ba45b9445d8bda118220ecc1508b9083e20e820f04dd0146010805089272dcc29d84b107b512261d2826f0831121643884a485cb0b945b342df8042008c5b78309049e0b7c29d8214859316e4164411d8c820472209c11705ee104a1aeca5506b909ae5b3819b04d512064ae87c288ff14a4184864a88a716e41d2863486bb2c541ae445188ca0142022c04507e10fe65b68529009a0fe2226cb6f09360ba4363443796da28641a544358926151405180f48867195c0c7442f85aa3c9a210c3a10c65107e2f2831f0291104e3a085b688232dd421b8366880f0ba424d841882930eb40a4424d96ea12c42f2847480a32d941328051031d05de126817681b71c0c06d41238cb2048c5b343f584f614ec32343eb8c022da2108c2111b5207d40fb8d851b062efc6d543df96e2287c23f43d989b60bc206cc30701b10f5e3fc8b6a8727098424242a3824a0a8a11ec23d0e55099e1338b7082e725d41c9416d82da05ca1e7c48916dd0e3e1c78b6e87970c7c1ef43ab90222daa0e8c27903a10ea61d48b7485530aa45ba42438d8a090a1c4c7d50fe5) (ReplayFast.packedGroup 6 0x18fa261c0131b0909d65b68a2f14ae29640c6870704e90a8e5b68b71114e25a458982a2892b198c24a44a38006234c04442c796d206340888721058d003e0078b6e840337446c184d51bb22d9c09182010c3e198c6e8867b0c3e12561f585f889173c4c36d8766890b21643a18056885f07d4131435396d621c41a9866b05f210ba23fc6c50f250ed61da84e482130b545b886330a9e042222ec1d90991116e321822e887f157c32744358e6e14ca217c7490d490e5e6e88d970f961fec11e42a79ba20a9c32d839707d613721fecf830aa90f466f28def16d2187c3fe867a878b128435043af96ea25f4261436f9a2e04bc0914367848e072a1adc96703610d5e7d183ae867b3dcc304430d88d20c3422d411d823a1b5a197c22b0881014600f8050864f084c0e543258f5a0ff426741459e2605143b340cd821a17c406642e19f36072c1d78212858b3ddc16242d78a063e62061c0c30aa50b160618f8a85833c6479642bd9e2e150215acf171e59002e005851c84c7002c28842579f9e155a0dacfcf0369091e7e78246846b3f442ab422d9fa206d2109cfd1048d05f6502817d140d07ee1708b72808b01145b8409f813e2daa0e2c35b03f5069606f842e83331f5437741738ad62dc20b8c3c516e104e64ba8484826704cc09c845c82df084c5b5412381c6048a0b6c6cd058905262e98b6e81c7135428240cd845a1e1205bc2cd0a7d00de5b4803714ae29640ab82d6806f00dc05b8b6d11a603aa05bc6d316e5029646986d680e322945428a6e806f01c401b80a50bca0332052cb73006e01c45b48b6f016e1254052801316ce0f44131831f02922c8c258862108fe14ac5b68a1906ce0ad4469848b01c6272c2b540e396d21f5419789510e2a05bc5378a9d0dde038a0a4cb75165e0dba071cb6902da21cc2a240b7863e05240bd40a5814a2da401b817b00e22dc41d684650b7902960388325064e2dc45b4803716e61f540b986ae80e31d3c05b86cb0d9a2da443887d500e219cc01b8ab511a60a4c1b082970c321b3c2d08aab0f3a2b5c1638171014a17d205bc2d716d1029650a8a0e80e32da45b680370faa066402688710e9e0a4c1c4863500e21e9c3d6823507fa19c4052407181c61d3c3c18ad715a21e745b987d510e20a4c0cc803716da02dc5b8895d00e20b5c0ab81b105da069424f8a0f142617d416340b78e9e2dbc2a387d510e218d4149804d006e0334239833d05ae1b34365805506c21ae455b81bf05860b04251826505da05ac23b83d7016e0af20ccc7d501c62d9c4288743156e095c14984350f1a1eca071cb6916e606645b68b6f00d60c240cd8529009a14f401b87d50dbe21c40ba851f0f4e1d3c1498389088218d430c83d706ae19fc2e481c5087e038a0cccb690dbe2d9a0a3c26d073100de01b814716d208144bf897d03fe1efa01bc03703310b860c782e10b69133605984cc8c5f340c34d414796de00dc5b98b75093601ac174853d06d20bec0a3461196da16b45b888a71646286455a83610daa0a8a01bc0370dbe2da22fcc6110dc217e223dc49f091a0382228ca57060510f6010801f00322d9406a845087070e0c317847a806f2da43ea876116ce2d945b78b690faa10f45ba8b73006e11345b688e70e9e147c43885070dad152655a864a806f2dcc33085b905d2151c17d849b00d609fc01b83750b2e094c37686368a33113c1af8b8088f711ec2a4443d96e61b4c28c8b6d14aa03aa1ddc3b7077610f2377c84b0fe91bae1d084910de118ce6fe86331bf5040601180210201051609d813f0d55050e0a181450d551b6e00c801b020103365ba87e10199192e3258b6c8bf31b6c2fc40c796e207c412880c68ce728841b34463874a09bc231419996de2dcc33082fb0ce500de0cc803680e3215455980708ad728642b5431183360c4236ec12d1dfd19e66cf86788afb1a8c2be46d7956a0d84551469991a60d4a0b9cb1502e5174e3f685d28ae33aac2b8440b88161f122b8c5710d311b56591896b03b20d843e946d396de0ba424d81a48d932dcc2dc859708dd1aee2ae8465141d1a7613d853b0d75193e4b48b048bfb2da430186df1ba1174e3ec85fd0ba50b8e212840b084a384434e8dd10cf50b2e17182ca821f2d9c2128e111b06043c1c6440996ca049c204441987fe3c2c78943c58142193a1a5c26f0742106207ecb65078a03f407c804f069519365b7853b0c991b1e3ab8aa28897239c24f844b14091aee3a78aa08887239c2ae8443140d1ad62f68dd10c05173e75585ce8d5f2dd43ba83a8882b103c5f38414880b110435287e2848b3ab412242e3880a0b8a23bcb7308ee2fc423542d3817e0b4a2cec59d16e9074e5b3819b0a52074a1afcf9115063e4a188c529062107ee1af81fb07091a0e2dc86828d571b245b6837f16dd04060808b6e8d4313542d48d848d3f10943ee83968bab365c2ea46998ba63ae476046918fd62da2347c24b0aa100f601e87288d1b25a40ee82c889971d2426546878e2608ac10c44d589aa1e1439f86b5046d19ee3e285870c8519e63c285f1021919de1cb85f109b119ce5b780df089919b65ba85b9059e1d2c0bc411d823a2db2335c2f706a519862dc82e90f51197e2dc866a8cb30e942dc87750299195e5ba85b9059d1936174849b06a9095e12b8b6686ab2dbc06f83550315)) (q (ReplayFast.packedGroup 6 0x1d9c36e81010286128a1b3c53906cd0fee05b8497035e0bf42a885c1046a0acc16ec2130395079670883c30bfa1e443ec87091d7104fe3098f0b027d044e5b5845d022506ae3b482310d521d9a043c1e5010d051612383fb05b904fe0a2813f0355122e174849b09fd12165b38d830d3d0f1e52c82a0828f1b34365856881ef2dc41e380f70aba051a15ac1290909095e7858ef51e6605243098223035606bc12b41ab9e163bd45b885f3056a122c0d5448580920df435e42958cc20a52193cef50ae205141118326828b3bd42b886131dea2dc42f982b5028a0c2a23fc7dd073111f607785b688bb1b2c36681f888931eec0cf40e39a2e17546cb869b01c510d63dd85de885f02b42bc86f681c7038c322874c883314ec174821485373c2c16a875c80fb2db45b8896905360bdc03e42c1892e106416043fb9ee618221e8c11108ba06321e1c2e10b010d3e2cb834e8733102c3218586858b0bf416243678be60d9a162c24b0679091606182c50489095e2a882fd04ad0d9e0d782fd0465095e2e08245846a0acc10981ca8463091436e420984121b9411842338b82030c12a82b306cd07b627582a305ba07b411982571ee60b5a1c9c36105b10de67cb82cc86af102c22d42d982220b621a9c80d0ffa116a193c1af05fa0c9a19ec2410aaa08d40e58213067a0b7206ecdd101ba080217fcf1305fe0b0400d801f05fa0ab4193c5c101860af4159832685ff3c4c16082fd0b82155411a81cb04260acc16e860f0efe1822170c5d50bde19e20dacf9d036908b67ce822c85bb3e741ab42cd9f3a0f0a15ecf9b04590ace7cd835685473de47c342579f460aca11acfa3046909567d1825683db3e8c0f6423b900a0af2118c47d0579088e16682bc841311f429f412d825a3c020f4c6a31e01066613b849c830f0b745b2413581d62db4130839308922b242c840dd81ba0f42028c01900a1036e33b80da823306645b540dd819a143a025cb69009605bc5b2400995ae002204fc43516d5012e06e847f074a2d9406e8b73009611fc2d287630821012e0258b6506f22da2025c04b16d100ce52c87210065012e5b7847f16ca1d8c0c380dd0b4a2dcc0758b6b0ec221c43a787e70fd204641a9832908be1b145b3806f026a0b7c28d804b0e66027c0c7413581d62dbc1bf8b6516d61d843f3818702320ca477b87e906a63a8c75c8e11094237440fa845f1b0a135430187910e121f64217823b0a6a0b343a786c500ae133c1ae8dd9142e213c2b28b671e6603747d1878315ae146409a80eb0da62dca09acd97046e04d47088dd107a104d61518f830c2a07a204fc107013d046623f85e50bb617845b980eb16de0c1c06e847f0b4a2d943b18b6b0e9e1b14037848516ce04643c5878304f60ba410a4119823204d40b0822283d33bfc17782fd0d1e0b820c3cb7308fe03742dc8b650ec60b3c25d82f501d62dbc330849b05d209fc5b4859700ca2dac3628369042e1a720a3cb711646160a06ec14701ba2dbc5b48b7112ba2d9450e8b7308fe12c40758b6b0ec2147c362874f0fce0e64267805706ba26744db8809060e18f419581b10db217320a3c0dd028e2dcc5b48b7116ca2dac0b7876108ea1f9c19440dd96e603ac5b2847f0ec62dbc330814709362da45b5816f05fe1b143a78255076e11d418384850976165c06e80650411051e23f8b6916e22d945b587610fce0fec19485e507f62da45b980eb16ca2dbc5b88307046212f450e8b6b0ec21fa43f3874f16e21b144ae878b03d2129c279836d1636061c0a3423181d62dbc183847f07f62da45b98b6502de1d8c2dc84b7069207a65b587610fd21f9c3a7887116e22874362895d0f1608c41cc8783133a18f419584fd0db207a21fdc0eb16de2dcc5b4847f16d61d3c17485b90cc20bfc2f283b7060e1e2c3c1827b05020d642cb42ff96e611fc5b7866116d62da40758b650ec21fa43f3874f05d2126c2dc8b710d8a133c31683fb0326165c140878309ea12d2140cb7316de0ba424d827b05fe0a040498bd70cea0174145428196e6024c14042d985b2063227fc77b06c913ce3a7886f109e08c2262caad15a21312251c4f3073908265b782e904120a2c19c87de819b03341e2447f96d22dd45b28b6b0fd61d82222c49b00d60c2427f43eb8dda07ea1d4c3230752037a1e9cf0b05aa17ca1d4c0850c7503ae0758b6516d21c4c3b043a794aa148a16cc72105b10a9e5ba83a7088903ae5b280eb16ea05bc5b4413b8d2e04ec15343a7987e10ea1cbc2e90069038e0718dee84eb2dd43ed8b1505261a02114c3a7045107fe52c86c683cf3c2c16a81e6829b2dac43883d281d72dac5b28b6d072e2dc44538ab503fe2da40a685e516ca2db41cb8b7104ea03aa0ffc47f072a1b144b3896b16d207fc1ec427584ea1fa43b042e1846a3dcc2e082e0872f2db40a682f50a46128c5f9865716e50c0e3ac88d715450bd625e8a550cae2dca075cb6b0e9e03ac3b083030f290bbe16a849685470b5429f414d96ca05345b982ef05462db41db824d0a5e148a151cb7114aa2db45178ab511a60a8a177c14d16e60ea41778a5516da234c07542ef96e612c41a742c98f960fac1cb414d96da2d945b58b730d8a2ad4469862d0b7214bc0a682c905521b1c55185cb16e105362dc86c511a618b451186c105ea0bbc5b881ff029a) (q (ReplayFast.packedGroup 6 0x45403f8085081e0eec1a48b1906e1033e2e38b2f16e62dbc17480c5019e14ec072831f06b211c2067cb73165e2dbc011801f0036345c0258a551d72009c7858f831bca3dcc15684130b620e9c2268b711dee2db475180511b2e175416a837f03ae37441e186b50a6a12a42f48539101a1c243ec83d307d208cc0f387670c26384430f40c587721db2033c0670f55030618d8420817f2dbc24d82030d0a063a05acb6b10e200fa059c2410aaa09540a281ca815f13e427b8290812b02d405580bf09f213dc236407d8176086a034cdd1101a125422d405f9ba217bc0fa85d50c06365c5b38d83084a1f741ab405b88e62dac09480c506821a4a005c00b04c6100c6e881f480a703542f3403f8bfe2daa018cb6f0ae20c24750402d96d61d3c1ec4027804e2dba015c4bb0619009e5b9802704f614ec01588d30bf500ae5778b73004e00c44738b6d16e6009c29d8547093609ec02f802d0f0e0ce4146806d16d6147c015402d8096002402f8b2f16da2bbc5b980270a762d9c026849b04e6014c5738af10b8e00b43c382c30caa27bc10b40318d3a2daa015c871005500b600688e716da14ec016878705862d9c29886bf0df61d54353821d044a016c2b780bb019d00b65b68b6706a2093c0b0867f035a0892015c8e30c46133a014c1b702be0fca013c49b0b8e2dcc59782e90096002402f807d00522d9c5778af1012a00b45b982e90b1210340598b730976012c02388e704e6165c015827f06362dac5b681e30aee03d40138442805b12b4373806900962d9c02388e704e615dc01680af08ae056c079803f00620daa057c04b008e09cc016812901fd01a65b6827f010601a204ac07d00be2d9c0298b73165e0ba45738aef0b8e02bc25d8589081a02545b680b304fd02be0c788e7009600241398b7305d211bc25681fb09da16341df856f015e2db4184827f010601fc060836c80d31404172402d888614345b5402980962d9c1398b7301260584034856d0b160c042cb802d017600a40e040af8cd215dc269409580a6063c5b98b2f05d22b9c57885c70b12189c20b842d06ed01f624d8b7305d200d4025805316e60ba41ac82150dce165c36486ed0f4101a60f9804b012a024c2b6867c80bf012c5b982e915de2dac373849b00be01a417d806b034a0da2034c5c715de014c5b58c2100be02bc00188710a161b2c02586e716e601a408083a906460d3c03e41018b8e014c5b58c2100be1acc39b887115de02bc0348b6d07022dcc174850b0d9605d424d8ae7157a0f743af86c304b501a65b982e90936012c373830900d102be24d804b0dce2dcc174864116da01a4473872680d32dcc1ac83cf06ca165c049405f96d62bbc5b98c2104f6151c1fa88e311ca1cdc3598871043e169a029cb73165e0ba402585c70012017c057827700a5017e5b3827300d2163402f406985d2126c03440af809600245b98b2f05d2171c057858d00bd02be24d806880bf15bc215805f0936105201bc03716d5025e2e08096801301445b58b690faa00243a788d30a3e05d436b400996de02bc5b88b2300a2229c2d68a1900122dac5b488710faa05d43a788d30c220d8455a87190e0a11045b9849306120b7c36a848f09de16e424540f782aa1b8a057c009074a2dac5b486df16ce21c43ea8b730b721d3c1c483d716de0d1c24980af0c6a1122004cb6b16d21f5402880090a3e05d4469874f0dad00260048b6f16d62da43ea805102022dc407b848082032dac5b486df0faa147c0ba8b6716de0a5c000832d0cb22dca07bc381137626f41f1400996d62da43ea805101ee2dbc5b58b6910e21f543a786351006107c00440f78e9e234c28f81750dad00265b587d510e21d3c2208855023205d436f8b6707ae147c02888d30c220d8414b804d0d9e0022073cb6b11a6044c08140e39b2e121204ec6cb0d9a055c1b0889903dd025e15e8609013901465b58051012e2dd42e2820480a32da42018e1116d600dc6f28147025e053468180e30c3e2db436f8b67009a1d3c43887d50882215413b8ea301ce365c68b83c30bda1e442968d8516de18d408c851f02ea025c0ee8f331f062dcc149829706c2131400080f716d61d3c43887d5088209dc36f8b6716de18d43e6814d012e2db423983b30cde01441e48159028503de5b88ef501ee0024591889d0ae204a40938f0b0cc20b9c11182ad0362200475c8ad70c2604fc1f2842302020bf43588f1304960e742f5855109ca0cf412084e70b0a07b20d8cb6701520d1c03f811a80132dc4591889d00120b9a0a3c3b7012d02761bc82dc812f2dac5b487d502ea147c04b8b7503f209d204bcb6b16d221c43ea874f0a3e05d408c833b0dbe2d9c1eb8b6d009a2dbc5b9809d012e06fc3ea88710e9e18d41498b231002051c3d3829703b22b5c0d8889d05ce126c2dc83910fe106fe5b58b6910e21d3c19d87d508822dbc5b684730cde0f9c0a1c1bf028d025e04e8b6b16d221c43ea874f0882215428f817502320cec36f8b6707ae0eac5b6804d16de025c5b984b10a761f54438874f0c6a0a4c59187a706c20a5c26281d9113a06c407b82e705da1a2c0048493093616e43768674801300241e6409d96d62da436f87d50e9e0eac5b6887116ce18d41878b70812f2dac5b486df16de21c43ea8b6d08820f5c337809d012e0562080cde516d2) (ReplayFast.packedGroup 6 0xe6c06e41998aa2066415981b18362072a028c051009506c612380030425008e0118b7480d701ac5ba40978006025a0a6c14d16e9009e0138b74835b000c1fd41ab80060c9a0d2c00304ad068e00182c4833b000c1164199800608d20cac00305fd0616001824482ff0e9c5ba41778d222dd20b8c0030cad05be00181de82d7000c126416980061042044c08916e9057e00182a882b7000c23a415980060b3a0aac0030e59054e3688b748287000c113412b800612da07cc97d16e902ee4bf8b74810b29545ba405b80060a0a006cb71143a05fc133400380062dc44b48b6901762daa001cb6b000625a405d8b688007000c02d804b00121694050800d07aa09cc5b783a5025601d412c804d01f203a202dc3a716d900365b78b6b0012000c02585a5074a0284095807507e22d9c0c288d311ca238c0068b6d054a016c04280bf8cfa201a042c00316ce061447288e3054a0aac52a804b010a02fc0ab87970b5504ae0018101009503e65b5802316d103a618c84e0801f003c00c801d06c901d607483f0807f0cb418c80a90eea068a016c2d309bd000e0a98b6916d6000c5b38b7300ea2da45b587eb10e2141c5b38027005a2dac5b488710fd606e401f402d96e225a409581430d9600b203acb6d16de055403a8323063a196203acb6f16d62da43f588710a0e055401180090b4a10c429d8577006e009c3a788d302de2ad428f863502861014196825100ea09940c780f90472175c3b782c3068905565b889690175054e5b4816f16c9000e0a98b71074a012c5b4852500062dac39b8b73029a169425885b902ae1b9c2cd800103e219320a9cb6b0e6e2da4292815314ba055c0a6415396d21fac58980270c9d031633e80c4829b2dac3f5814790e20862004c00900950516274824882872c4c21f413f96de2dcc2498347027616e417487d682772dbc29d839682671c4c1f1412b94ba1d6a064c27303360cdc0644119897a189205dcb13004e02ea066cd17025e033208acb7104a204aa079c5a30b3e03ca080c473074e2db2074c0e902e103fe23981fd0d7503ce243849881db013c0268436818b0fc401c842b0cc902ee3f5862a816b1ae417240b396da192415840af945e03e2034c40b00d102ae0b482da812b2dbc1c2834d031d023e5ba80270a1101ae2af897f054d00de13b827301fd008e43887eb004e1d3c011804b001201aa011ca550fd621c43a7807f00460284025402380461d3c01387eb04e200dc438867d05a601f4047828512fa25fc2308b73015e14ec23585150a2602d40ba815305b2126c39080c480ff09dc05f873516c901f6055808b043500de43887eb004e012c138874f017e028403f80090cfa01f40ba851f001a07e401b8aa280ff1fac438874f004e01ac02580a10fd6009c1388a550fd621c402580bf00fa1d3c013828500fe1fac4fe80b480ff00dc551406b82ea147c22081f90ffe111a01bc6b90096061410387cf16cd008e011854716e5008e01b802300fe01aa047c58b0af6182a03fc7430fd621c403f80b5011e058c09987ad0309023e3f5804b006e21c405f80a1004e02d40ba851f03f203b410d825f09561c843ce87ad0c8d01fe5308a6302ae0862035c0370046012c050806b0fd6009c5b38273039e01fc438874f011e2d9c0e78161009609cc0e481750a3e0cd435381f90d7218fc5b6408f839a06740ba851f037207e45b680ed08360b4c3ce8195095501fe0b58b72806f00dc025402380961fac05080230b4a023c5b9816b096201fc13b86b280ff0b4c03f860a811f16940508b6704e605840cd807f012a086a011c0a10fd6023c06b8023004e0d24076843b14be05d4147408f81421fac013808f00460d24076843b14be05d414740b181760c02011c7eb16e605ac01182770851008e0358023003e009c153897d12fe19f40588b670982170c34340b18fd621c4285408f804e1fac36586cd0142150c5b980b112ea0a3c2af80ed016612cc047852516cd02ce5b9816b00d607ac14885bf0b660b4c271827704f209cc0ea832f0e7a2d9a058c0270fd60a9a047c49b034e028400d8273015221c43908229041e12aa042c273011e066203fc5610af619f203ec0b100f9009e52a808516d6009c2d88ef716e23dcc03f8f33165e30842e38871020237447088b7316de0ba475c804b1f061ab468b8d03025e126c226842f01e617bc2ea8d971bca07d4301820b07361e4406e8601029202cc29d8359042a00d423880930f4211ba089cb6d1d460dfc0eb8534819f04346cb842508fd01fe52a8b73165e2dbc17480270b8e16c45b880cf16d6040403f80f3075101fe5b780cf063a295401385b116e22dcc59782e9009630842e380a102ea044c079864d034e01fc14784390b320b4408280fe8227295401385b116e22dbc067832316e62cbc17485c701e618ea080ca55004e30841d7859d099605d44bf818c81ff1acc5b340f389361332067ca55004e16c45b888e70a460db45b68ab716ce05bc1e040b39e16088c1e983e905aa0d9c17e813b016606ac14d40c58c520f7205fc27704e60a645b34085965e2dcc04280cf0b8e2dbc24680bf004e1ada05fcb7107421bc41d3831716d9021606785c7165e2dcc5b782e9018a012c06a848d14aa14ec18f8177042a0d6401a84710c761bac2378b7101de152c05f818f041a)))) (q (q (ReplayFast.packedGroup 6 0x3794384861309b215f410484dd035e139409682c105fa061430d85b905d2126c05684891de9002e006800b042e0d72015c44f06be00340298b670e8600e402b885b109a00ac0298b67156e1d0c01c887304321fa43f384cf154a0624070402b84d200ac5b7800b80a62d9c028800b020e023a015c95d04da282a006cb69005602140298b6716d21d0c037800d001500ae029845f16cd003622c810a80172da46f2800b001a3e0c33180531b0607dc5b380511ba207d42a680ad1e663c2c2dc8f730c1a007c00c803916de3ae4369837f011e118c2d4896d1dea04142f48793101a3a8c08987090a721f640d781950ece184c708861e801b16e41db877d16dd002e3318de500a6360c0fb80091ba207d42a6800b16d216e45b3803900961b9c0158f331a2e0434044823f001a126c5b7400d801a034c0c38e1108be165c7518b6f1d721b4c30080cf02aa0564384861306fe032c77a857d02921d9c27282c101d100363318de500a6360c0fb80091ba207d42a6800b16d2345c0868089047e17a401c895d1e6602b402581271ee62d9c3a1860d035206cc090811f01c601b411581050f96187438e8f830f2601bc75c86010d56057c751810b1dea003404640e98c36040a015c6e701aa056c1db8491005502260298d8303ee135c3318de50d6a0024302880c810b014c5b387430d9a1b2c501853680a7012c0428b6d009a09cc044846900a502be10d8bc5044902260428b6d009609cc12180d102fe02240ee8b73011e2dba044c0850111023e24d86828113012c139809b16da013401c80e90486281c4718b6911ca1d3c1ec408580722ad45b98085021e286446981ff0112148c52b836102ae194c504835d03ba127c3418b6e810b148c02581270072023c04d80d504e602bc1a48b7316d202142dc82bb092202b43a78595156a12f452c812b0ec61a1c5b7843d01fa101c32f8707029627340a8832a811f2da40428b730b720aec05684910072229c00f801916de0ba4203865f069627340b94085807202141d1808e830f00e402580d501ae25743c9417f80960134139809108d2014a0b4c7cb0119054e785870b0be505262be8208811b184c3b381490359022e045808d036d04a63a788710f5d021e0238129010d05363c58b6b0e9e1e0a0a3c2230dca02da060c0c116d504765b6811d007104c65b688d30a9200e2087c0390d9625ac3c941039f06068a02dc05b16d1039e6e8835316d101260818049025204044ae8b6f0896039a081c03906122dba080c0d70d8a185a073c05d06fa1d3c14582e916e50246139809b0486049c06880090122039c10b8b6881d3157450e83e081cf257439c835d0aba1a52065cd97021d03167b98f83012d01fe77b8b7105aa02da028c0510012039c5ba4039818a00e40688b6a807300e45b880c50202012c0508b6b010a2d9c55b836d01ae1cec55381770d8a1eb40a9870d0f2e1e0403f8187083903165b5803916ce2da443881050e3a2dc401c8b6716d6032c074804b16d2040c2d280a10e8601bc1d280c4820b2adc36686cb00aa238c0e7410396e22dac074803901ae2da400485a5009602845b38743156e147c438821700ae01bc02a871d0f0607fc08281310196058c1f0814d009e1e2420e40c5830e06fc06240e980722d9c04f8b688197012c2398b6d11a60bd4081403996d62dc4074804b04e600e402380a10a1a148c5b4874f10e2086438982f480732da401c8b6a81831d3c0a3403996de012c0bf8b71001210c40608251007203a40e0852281830304074874f08a103060c980e911a61d3c06086cb0dad03063a7819307b1016e43882c6807303040bf8b71001216940258273014203a4469875902d200e42b982f5035500e6025817f16e20024218819304a21d642d280e911a6016c025817f16e200e400484310326094436685a501d2234c3ba81d50aba0d74504849f01960d8a0eac17f16e2169402580a104de0fc202dc05b097a06aa0b4c67d0afe15cc169807d0c15030607488d30e9e147c36b407996e210c41288079031500e60bf8009007205fc5b883ad0b4a05a40bf8b7103e6012c2188039009603540608b6e82d305a45b9403983aa05fc5b58b6910e22dbc3a7804b0e26159c2bf85730f361d842208277001200e20eacb7116d62da43a780e908a22ad40ea80d707b20bd418141d580962dc40ef80a104e605fc2d283ad08ca0fc40ea85f7017d077e004817e80732dc41d68465014207541f88667007201ec0c782d300fa182a0bfc17f01d303a45b881df16d503a60288b710b4a012c13980a103c619f45b883a516da012c0288b71086204542d28273014211cc026807501d1078e5b687630781077e5b681b901a107565b880a10b4a0eb42328074836b384430f41ab956a2a8a0b3c11b0355053608b85cd0a42059a08dcd17025e0bc2068c74f029a2da204ccb6704e6057408d4091809a09cc5b88115014211cc21885e280f307cc04880d10132169403a8078833b0a8c0ce8f7305ae0b320d8c2e103c9031606283ec822b004400b8114833b06c40ce81b4800712c4001866c839f0abc1c940c1891a03020e6c73705b1072e2a18444819303245b341c982ae0f4206cc0d9009502ae0558b688167287405941c18a5e0212080c04b02022dd20dfc29d00a1002e0058b6880d3374403440dd9b2e) (ReplayFast.packedGroup 6 0x6c00e805d06d2239c3258094800b00e4002402196da2b1c39b8b7300162dbc29d82e916d2000c5b888a714320c840108029004a259c1ec402980162dcc2588b6f000600e4002402580160fdc24d80348043003c4b58792800b2db40078b71114e2dbc02586e716e6002c5b48381004a001400580ef09250016010800b0026126c17480290d12037c03681a7000900965b6800f16e22864453800b0936002402586e70a760ba42dc84b104ca063c04780ad0ef607741de802b0e020d543ba84af034e009417b8a0e807b2dbc24d86c516e6002c29d82e90b7212c45b4804b0012169405083a502e2114c38982bf006e00b413286f1007a08e2016c07d0059017e08b81370d960f6202acb670b260322024c0091ba236140fb81f50016345c02486031c221e42029c04b025e345c0048053062a0bcc0a98e1101ba15c2029c04b025e345c6c28f0b0012374411e84d10ae217cc00f81090462384426e40518282025a027c05d056a021c2ba40498baa130c086403996e616e40724005800a28644388b6f00161cdc0b6829f0f62076413d81830f720bac0e488cf141e062401c8b6f070a06042788959073e292a01cc5bb04c100ae069827c805310645b7401f85820bbc5b8401788de024c00ac47d06e5003e5b5800f001500462aa819c801f05ac5b9400d96de0054008801706662dbc006801316d500365b78543057212fc5b381d304d60c440b0818f01222daa005c74f001a2dbc005800f16da2ad44698b730fee046413d86ec8017007c0078b6d11a600e45b785af0262002c1c28a19114e2ad401483211b0a07dc00680091ba207d41318ea1072a340c26a86030a4e129475c804b06de1c445b380e7022e1e6413d8b730eb204647b9814f1f060ba41ed805106d6025402e800501e20ab45b484c7036a00ac1ae845502b500ae2dc819f08a60edc0d24029801e2db44698ab500aa147c5b4401f801e2db44698ab50d9a1b2c02a400f801a00246e8800b0072012c5b48b6f1d720dfc01480531b2e1d3c1088b731f063dcc024801f0d8a1b3436581051a06345c0528b671b0a0f1434d812f02463a8c08981b90c060d4c77a87090fb200ac0078ea3009604bc68b8b6f06fe3ae401c801b05e60ab408d86130ece0b041f481990b8238441da8144801f126c007401f96d2085c0248b7300522dbc005803900be007c0068039009e03845b98b6f010612e425d856301b1020e00680290dda2dba00fcb69001a0304389874f00522dbc004804b003e00340148b6f0ab21bb200fcb67009a007c26d86ec80bf093c028cb6f05d211ec1b9404f801a127c0148b7300160124027843316de01442ac86ec80a3003424f802916e6002c024804f08661d3c5b4805116de017c5b981930b2e1bb202fc51f16ce127c5b9804f08660584025804d00de00e402a86b9011606dc05e847705da0d6c1ec404f893e013c5b7404996de00e44738307009201445b7827f001a00a45b984bb0626020c4738b6900961b343658105016a0152024c0e1001a014c5b7802916e6014413f84bb0626076c3a78b6910e22f5c174849f051601b43d885b909ea017c5b780530e9e2dcc006800900a209fc25d81f102e23bd46f284f515ae2b441838f33034e239c7b98f831ba2365c108837f1d722da4005803900960ffc4ae83c5065228ec024835d0f26180c2f48d031a2e1a6c09782ad14363a8c08980db076208bc0b4405f9e16017c0ee828080bf0034004805316e601445b7827f097607c40b88ef51bca1d3c27a8ad715a20c1c79988e71ee63e0c6e88d9704220dfc75c8b6900721e4c0be8a071d46044c50d83c507620e0c30185e9101a14e438481af0fb206543b381b50c25014e5b986d28053014c13d8b6f06fe3ae45b4800d0012002c01c808904f62da43a7878311c623943c78b69010a21c43a7827b0f06238c47281110c6a012c026827300be00e407a830f143e085c3a7878311ca238c025827300161b2c08287ad13fa078401987210d72058c5358a6d005204a2044cb671b061d0c55b82a1078e07dc3c187f70f5a133c751811316e625ac3f484c90a8e1a5c2fc8d970b5221c42e887730e3a340c11b806901120bd477a40898e1200242fc8d971ee6012c7c18f3300721f6401581af0332170417e82c10ece046c309408596de151c5b9405f96de017c2a38b7280bf012c02f804d173a0284051827b16d2002c3a780850f061ae455b88e311ca022428f8b688113133c019872102c629ac5368129036e0e2c1f9816501ed017e025800d0012028405180531e6609ec75c8b6f16d2002c01c8b671b061d0c55b83c70f061fdc3d684cf1d46044c5b98f8312d61fa42648547064a1a5c2fc8d171ee6365c02f8f0b10e217443288d0302cd02163a7878311c62da4472851f03c1014e13d814d16d1014600686e70095012601c895d0092012a027c2e9006901262218048805702dc372823a803f2d9c1398161016206da006c00d0071002e01c800b001b05dc2c7400b96e6002c006803916da014c5b38743009602cc0428a190562013c06a840900de2da2006cb6d00a62d9c3a18039021e2864469811c80172da40298b67020a2dbc0298d8303ee2d9c00680511ba207d401c800b143a340c26a860314323a8c0eb837f00563ccc3318f7301f6007c00c8e110f22345c3008eb90402)) (q (ReplayFast.packedGroup 6 0x3ae41bf86130afa006c003800116da00140078b6b012200045b68b6f00060c245b984b10a76126c09d8638800f00540008ea31d72184c5b68b6f06fe003c0048f3316ce360c212838d09ca07a400f82fd0496005c68b8b671b060004212800f00120e3427280151d463ae43098b6d16de0dfc0f480030612340c0978dd11e66001c0008b6d16de000c1848b73060a0072003cef505963e0c120801109362dcc16f813b0952001c6f2401796d600045b68b710142045400b800a803b2dbc1c780650cb1006600c8b6708be2da200dc20900fd00660008b6d00062dbc196801916d6006a00cc00916e2045400c401b800a003c4ae86c50e72085c5b4401988e601e200acd1700323614086800900062d9c0008b6d0a5237445b48de50bd2384400a861f00961f74331804d1b2e01540cd81bb038e2db45b783090075006600e8b6b000600045b680190036027c5b4401b87822dc40098b6e8033345c2ea8d9705c6006422f8b68803318bc5b2400b96e202841d2800300022db40028b7107de1694200816e8007002c5b5400196d62dcc00c800316e200041e0800f0d32001200cc00316e200045b3873700ee00643898b6910e2110442c8b65022a005a00cc00316e2002c2588170802f1cdc00087130eea2da4438844104ee21640214003802e003c002895d0f250006001801916e203ac004843104e6002c00d822103e600945b7801916e2002400180eb014209cc00d80af02c62da401980010006003c00480eb00322dc4139801b16d208843898175000a2db430c8157084e00845b9402581522dba00dc00f000a2db400c8b7116de006c4bb86cb084e00845b9401b80322dc400180eb001210c40058b6f000a2da4196825104e6006c06b86c50d9a1be40128b7101d60024218800b00021b9c054402580b60634088871b0e42009425f831d056d0096004843100160cb412885a5007e1dd405c816f0b8e0f8a00dc003001603ac5b7800516da2da4196801916e20024012800f000a2db45b48003003203ac09288d50cd60d7423c801a804b00940008973119e029c03c40258b860f6200dc00916e210c405085a504e600141f081c30082094403c83f100ea000405f871b0e2605d402d400396da003c00d80250f262dcc5b3802500062dc2012cb6d16e600940078b6d16de00140148021090100a65b78021005203ac00d80fe805300243628b6f16d2002c29d84b101d602842d280d700521c4c01b83a50b720ba401680448053002c2588170804b005c5b84021801612c40028171137a26ec1c0813280372d9c5b488710036002c0028973004204e43898507039d0086075800f000a25745b880a10b4a07745b680210d9a23541ae84010c6100862e3800512e62d9c5b48871003618640e689b1015500767088d831a2e04345b38425001237441cc8b69013e1c4200dcb670e6e017c5b440038006002a00ccb6d000a005c0078b6d12ba1e4a00bc00f000a2dbc5b4800b070212044de89bb136e0f8c3f3809c802b37442f481b5073237ec6fe83150c0e0cc2002cb6b00963c2c00780091ba23ccc0058f7316e612c45b782e9000a2d9c6c2827303ee07d41318f83092600e400b8b711dea006406b86c51a06345c024836f09aa04bc373849b0c06379411f84d9003600544738309063a0f2c06f8b6d1d4206844f4819702ba229c2968d97059204d40298031038a0bf40a38eb91d9a1a242e081af0c2601741fe87670e163c4c2f585dd00a100565b98b6f000a2d9c0058493096200e400b801900960cb424d86cb0d8a035c5b882730a760ba45b483810b7221c400a80990486072c127874f04a60fac02783dc802b002c025832d093609cc29d82e90b722db400e8253034e2ad417b80ed0812005200ec49b0cea01741b4401b801e002c025832d09361b9c36686c501ae2dc429d82e90b7212c40ee81d9028606f40478675034e176407880470d16017406f829502020dd412e8387050e120c1ef4019802e2dc40058b7309622dbc01c800516ce0ba45b4887100322db4184874f0432015c389801b00962db40268529061200241398a1f0dd2156c1fc808106f6026c34a813d00e601ec03080f30829006e00e81dd0036085c23d401d801e2da410b8a068033007400c801716e2003c50c800b16e612c45b780390926012c0028b6704e60ba45b485b905f211ec50381dd0d1a19d4023801b0a2e13ec233802f00b100760608b6880372dcc2dc800b09622dbc01c82e9092614ec2a5401996d21c4c060401780162dcc2588b6902e21c4c06080d7007900165b7849b16d221c45b7800b07021cdc00c8b730012000c5b88013009601bc0bc8005061214ec17485b909620f743dc87b5092604fc00b81070352026c0338ab7095e064432e80708033003c0058b6f000a0c241bf8737084a2dcc1748b69070221c47b9804b1e1600246e88f3301ae1b1401e8d031a2e03345b88ef50942126c00981f51b2e0f7413186030d361ee43de87b500d20ad4185823f02820064751852d0a7206bc00d824304e60b8c0d880cb0be608c417e8f13018617ac062401b96de00145b9849b00160c24174853b0b7212c400b40198096126c005830905d21b1406b853b0b7212c410a8343067e185c0938016800b008406b8b7300162dbc29d82e909621b2c24d803d16e200145b68ac70032) (q (ReplayFast.packedGroup 3 0xc5b4801110e200540078005000e126c17485c30c6a000402580030022003c0068037000e001400488710d8a1b340ab8013039a1c8421a8b668017000c0058b708007000c5b440018002034200ac0010045004e000806a80230004013400f80020a9a006c00102f5002e000858e801300040e84007800203e2002c0010175000e144800180020014003800316de004c5b540018096001c001800100122db2002c007000600045b680050096002603180c7001500160258007000600045b6800500c61b9c04c800d0315001e0258e111b2e00640008ea3002a00246e882111a2e175430187910b9e2db40eb852d16de) (ReplayFast.packedGroup 0 0x2dac5b9800b16de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400086008004000000080004000000000000010008000000460000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400086008004000000080004000000000000010008000000460000080000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400086008004000000080004000000000000010008000000460000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 54, 58, 87, 100, 158, 175, 206, 219, 229, 230, 235, 250] 0x400086008004000000080004000000000000010008000000460000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j13.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)

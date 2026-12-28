import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15587a)) (leaf 0x16a2cc52895)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1111d9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1da3346588d)) (.fork (leaf 0xfe1bc35867) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844e891) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1161bf)) (.fork (leaf 0x1ca19431825) (leaf 0xb956b236))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62744d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b6354698c3)) (.fork (leaf 0x106a0b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x4f01e)) (.fork (leaf 0x1622b44682d) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1be17c2b81f) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2744c895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21d439865) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1161a7) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ae33c638c3)) (.fork (leaf 0x105169) (leaf 0x120890))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23a473869)) (.fork (leaf 0x17e2844f897) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1b235c63857)) (.fork (leaf 0x19623445883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e22c4578ad) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2bb)) (leaf 0x1822e45a839)) (.fork (leaf 0x1b21642a849) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1a224446889) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de344678cb)) (.fork (leaf 0x1021c434851) (leaf 0x12689c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x19a324628c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0x11e88c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3646a855)) (.fork (leaf 0x20220430841) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12620c09803)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822f45a8ad)) (.fork (leaf 0xe619431843) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e6394718c3)) (.fork (leaf 0x1722644b889) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1a233c64851)) (.fork (leaf 0xea1942a835) (leaf 0x129822))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1762b45582b) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d236464889)) (.fork (leaf 0xe21b43582d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9611421803) (leaf 0x10f1ed)) (.fork (leaf 0x14227c4e899) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3183305609c1202344200c) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x620bc1682b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(start h 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 70 [72, 66, 78, 86, 102, 6] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1578fe)) (leaf 0x17a2d452835)) (.fork (leaf 0x1b21642b855) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1f636c698cb)) (.fork (leaf 0x11518f) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1da3446684d)) (.fork (leaf 0xde19c2782f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f63cc71873)) (.fork (leaf 0x15629c51883) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x19631461883)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de39c71867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b635c69893)) (.fork (leaf 0x1021fc3b86f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x79072)) (.fork (leaf 0x1de2c4578ab) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xd619c32863) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023846e8d1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ea1d439865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d22c454889) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1a232463889)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xcd593242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ae31c4b857)) (.fork (leaf 0x19a2744688b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc48831) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1ba1742a81d) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a625c49883) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19e32c6388f)) (.fork (leaf 0x1e61cc31853) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1161a5) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca334648c5)) (.fork (leaf 0xd219c32829) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x15224444809) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xba1340e80d)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14d8ea)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1822fc5789f)) (.fork (leaf 0xe61ac31843) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3a4728c5)) (.fork (leaf 0x13e2744d893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c234466891)) (.fork (leaf 0xfe1dc39837) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x2023c470881)) (.fork (leaf 0x17a2b45582d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b633c6588b)) (.fork (leaf 0x1da1b43584d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1de39c6786f)) (.fork (leaf 0x1822844f891) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1c23646a899)) (.fork (leaf 0x15e2444788b) (leaf 0x107607262))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x20230440841)) (.fork (leaf 0x1141b3) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1568fc)) (leaf 0x1ea2d459835)) (.fork (leaf 0xc21642b855) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f63746d89b)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1a23346284d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12581a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844e821) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023045c8a1)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x17627c4d893) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e6354698c3)) (.fork (leaf 0x104a07) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x6a054)) (.fork (leaf 0x1da2f45682d) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1021842e859) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfa1d439855) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1d22a453889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ce33c63847)) (.fork (leaf 0xde1ac3184b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23a472869)) (.fork (leaf 0x1be2844f81f) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ae34c63897)) (.fork (leaf 0x13a2444688b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622bc54831) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 61 1 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f22e45a839)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1c23746689d)) (.fork (leaf 0x340580a012223846010) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233c6384f)) (.fork (leaf 0x1e61d439863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ca334628c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17a2744a81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1aa3144a855)) (.fork (leaf 0x14624c41803) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1322240c809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xd619c31823) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b22644a889) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233c48851)) (.fork (leaf 0xf21dc39857) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x2023f470881)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x19e3346588b)) (.fork (leaf 0x1da1b435865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23bc678af)) (.fork (leaf 0x14227c4e821) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23646b899)) (.fork (leaf 0x11218d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62ec59893) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2b3)) (leaf 0x16a2944a835)) (.fork (leaf 0x1b21642b849) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16224447889) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c43786d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x109147) (leaf 0x1e634c59873)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1a631c61883)) (.fork (leaf 0x1ce1dc33863) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e636c69893)) (.fork (leaf 0x2022043f879) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xc214427811) (leaf 0x640a813024043084)) (.fork (leaf 0x1de2c45788f) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xe61ac32863) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e639c728e3)) (.fork (leaf 0x10d197) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21d42a835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1b232462889)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x15a29416825)) (.fork (leaf 0x1822c456831) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(start h 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f62f45d83b)) (.fork (leaf 0xfe17c2b84f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19e32c4784f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2bc53827) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce324638c3)) (.fork (leaf 0xf21a432829) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1922a444809) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7a0d40e815)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd219431825) (leaf 0x11b806))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2744d81b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x85)) (.fork (leaf 0x1622b45288d) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1181cb)) (.fork (leaf 0x1da1b42682d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xca15424845) (leaf 0x114a27)) (.fork (leaf 0x1c22844f821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xde19c27847)) (.fork (leaf 0x1722d459835) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1857032aa)) (leaf 0x16a2cc52835)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19e27c4780f) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1ac3382f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x107145) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227448821) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ca1d432845) (leaf 0xba56d236))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1762744d81b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b635469893)) (.fork (leaf 0x1021e43a859) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x5d03a)) (.fork (leaf 0x1da2b45288d) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1762cc5583b)) (.fork (leaf 0x1021842f85d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be33c4784f)) (.fork (leaf 0xf21d439835) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622a453889) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xda1ac3184b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1d239c54869)) (.fork (leaf 0x17e2844f88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ee3646b857)) (.fork (leaf 0x19623c45883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xee15c1b817)) (.fork (leaf 0x1822c4578a9) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 60 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2bf)) (leaf 0x1722d454839)) (.fork (leaf 0xc21742a81d) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a228448889) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1a233c6584f)) (.fork (leaf 0xee1d439863) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ca324628c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x17a2844e81d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba35462895)) (.fork (leaf 0x14622c41803) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc214426811) (leaf 0x18620c21803)) (.fork (leaf 0x17e2bc5382f) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822f45689d)) (.fork (leaf 0xe61ac33863) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e639471863)) (.fork (leaf 0x1422644a889) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1c234467851)) (.fork (leaf 0x1ea1d432835) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x2023fc70881)) (.fork (leaf 0x1762bc5588b) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x19e334658c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844f89d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1c23646b859)) (.fork (leaf 0x10e18d) (leaf 0x131832))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xda1ac1682b)) (.fork (leaf 0x1e62d459893) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(start h 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x18c7112ae)) (leaf 0x17a2d44a835)) (.fork (leaf 0xc21642b819) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f636c6589b)) (.fork (leaf 0x12223c46889) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ba3346288d)) (.fork (leaf 0x10616f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1f63cc69873)) (.fork (leaf 0x1662ac51883) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c631461883)) (.fork (leaf 0xde1a433827) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e635c69893)) (.fork (leaf 0x1021fc3783f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x610a212422843084)) (.fork (leaf 0x1622bc5388f) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xce19431843) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x202384688a1)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ea1d439835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1d232463889)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xce595242))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2744888d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x7a0d416825)) (.fork (leaf 0x1822c4568a9) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 62 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f62f45d8ab)) (.fork (leaf 0xc217c2b84f) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16a2644a893) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de33c6588f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12781e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21a433849) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15226444809) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xda1341680d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1c61cc35863) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1d2394628a5)) (.fork (leaf 0x17627c4e89b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233448851)) (.fork (leaf 0xee1cc33837) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x20238460881)) (.fork (leaf 0x15a2ac4682d) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xda1942682d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c48821) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15e27c4888f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xea1942a845)) (.fork (leaf 0x1722d4598a5) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x188f0a2ac)) (leaf 0x1722d44a835)) (.fork (leaf 0xf21642b855) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x10d18f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ba3446684d)) (.fork (leaf 0xde1ac2782f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f63dc79873)) (.fork (leaf 0x15629451883) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1d239c638a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021f43685d) (leaf 0x12c828))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x72064)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x10218428821) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x116a2b)) (.fork (leaf 0x13e2644b893) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xea1cc32855) (leaf 0x1288a0))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d22a452889) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1151c7)) (.fork (leaf 0xde1ac2582b) (leaf 0x121812))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239454869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1be35c63857)) (.fork (leaf 0x19a2444688b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822c457831) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 61 7 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(bitC h 34 1 4 (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1101b9)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ba3546685d)) (.fork (leaf 0x16625449883) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be3446788f)) (.fork (leaf 0xee1cc31853) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca31461845)) (.fork (leaf 0xf21a433865) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x18628c41803) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619c31843) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ea394718a5)) (.fork (leaf 0x1b22844c889) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21dc2b837) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x2023e470881)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1b43582d) (leaf 0x123896))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c22844f899) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1b235c4c859)) (.fork (leaf 0x11718d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc1882f)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(bitC h 27 1 1 (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2b7)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1b21e42c857) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x106131) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x14224446889) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1da3344684d)) (.fork (leaf 0x1021c437831) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c634c61883)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ce31c53867)) (.fork (leaf 0x17a2744d81d) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1b235462895)) (.fork (leaf 0x2022043e841) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xd619431823) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1ce394718a3)) (.fork (leaf 0x13225c4a889) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1d432835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x110a1f)) (.fork (leaf 0x1762b4558a3) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1b234464889)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x122894))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2744680d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762d4598a3) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(start h 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(bitC h 23 0 2 (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be33c6384f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1d21a432829) (leaf 0xc8589310))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4d897) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1be3646b857)) (.fork (leaf 0x13623445883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xea1541a815)) (.fork (leaf 0x1822c4578ad) (leaf 0x1696cb594)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1ca1d432863) (leaf 0xb8569236))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b62744d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ae35469893)) (.fork (leaf 0xee19c2b837) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x87)) (.fork (leaf 0x17a2c45682d) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19a32c6288d)) (.fork (leaf 0xe21bc3584f) (leaf 0x124898))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844e899) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1b23544c859)) (.fork (leaf 0x19e27c4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xde1ac2784b)) (.fork (leaf 0x17a2d459895) (leaf 0x1816fb2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x184f022aa)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f637c6e8db)) (.fork (leaf 0x15e27c4780f) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1da3346584d)) (.fork (leaf 0xde1ac3384f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x103145) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844e891) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x118a2f)) (.fork (leaf 0x1ca1d436865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e43a869) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x5702e)) (.fork (leaf 0x1da2c45682d) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1f62ec598ab)) (.fork (leaf 0x10aa13) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21d439855) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x15229c52889) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ce33c638c3)) (.fork (leaf 0xde1b435863) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c64869)) (.fork (leaf 0x1be2844f897) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee3646b897)) (.fork (leaf 0x15623c45883) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xea15429845) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622bc56831) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 60 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2bd)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xc21742a84d) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16228448889) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1a233c6588f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1aa324628c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744681d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b23544a855)) (.fork (leaf 0x12622c41803) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x14620c11803)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822f45a89d)) (.fork (leaf 0xe619431823) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b22644b889) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d432855) (leaf 0x1298a2))) (.fork (.fork (leaf 0xde14427847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc558a3) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b435865) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1161ed)) (.fork (leaf 0x14227c4e891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1c23646b899)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x18bf102ae)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xc21642b849) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f636c6989b)) (.fork (leaf 0x11718f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1a23344684d)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16629c51883) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a631461883)) (.fork (leaf 0x1ce1a433863) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee39c718a7)) (.fork (leaf 0x17627c4d81b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b635c69853)) (.fork (leaf 0x1021fc3785f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2c4578a7) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1822f45d89d)) (.fork (leaf 0xe619c32863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023846c8a1)) (.fork (leaf 0x1ae27c4b893) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xea1cc2a835) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d22e454889) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1b232463889)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee35c4b857)) (.fork (leaf 0x19a2b44688b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x14227c1081f)) (.fork (leaf 0x1e22c457831) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 62 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xfa1742681d) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x19e32c6384f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d21a433865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19224444809) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xae15429813) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe61ac31823) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3a472865)) (.fork (leaf 0x13e2744d88b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e234466891)) (.fork (leaf 0xee1cc33857) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x2023c460881)) (.fork (leaf 0x1da2b45588d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b633c6584b)) (.fork (leaf 0xfa1b43284d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844f891) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1c23646a859)) (.fork (leaf 0x19e2444788b) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xba15426845)) (.fork (leaf 0x1161b3) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1887092ac)) (leaf 0x17a2e45a835)) (.fork (leaf 0xb215c2a849) (leaf 0x20238440861))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0x12589a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1f63dc798d3)) (.fork (leaf 0x14e29451883) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x202304588a1)) (.fork (leaf 0x390360680ca18822024) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e635469893)) (.fork (leaf 0x1021f43a83d) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x6d05a)) (.fork (leaf 0x1da2b44682d) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1021842e851) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1101df)) (.fork (leaf 0x115195) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1d439835) (leaf 0x128820))) (.fork (.fork (leaf 0xba14426845) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1622a452889) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x38c3986b0c818e30843046)) (.fork (leaf 0xde1ac3182b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239464869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee35c69897)) (.fork (leaf 0x15a2444688b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822c457891) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 61 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0xba1542681d) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1ba3546689d)) (.fork (leaf 0x12e25449883) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de37c688cf)) (.fork (leaf 0x1e61d439853) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca354628c3)) (.fork (leaf 0xe21a433865) (leaf 0xc4581300))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17a2744681d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3544a855)) (.fork (leaf 0x18624c41803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x15222414809)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1c61ac33863) (leaf 0x11a804))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da394718c5)) (.fork (leaf 0x1722844c889) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc39837) (leaf 0xeadce252))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x2023f460881)) (.fork (leaf 0x10f1ab) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0x123816))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1822844f899) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1f23646b859)) (.fork (leaf 0x11518d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2b5)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xf21642b819) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a224447889) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1da3746688d)) (.fork (leaf 0x1021c437851) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c632c61883)) (.fork (leaf 0x1ce19c31827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1422744d895) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea35469895)) (.fork (leaf 0x2022043f871) (leaf 0x12d82a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x17a2ec5689d)) (.fork (leaf 0xd619431843) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ce394718c3)) (.fork (leaf 0x110197) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1a233c66891)) (.fork (leaf 0xfa1d432855) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10ea1b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1d232462889)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x122814))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1da3945686d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xea1941a825)) (.fork (leaf 0x1622b448831) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(start h 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xbe15c2781f) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be33c6388f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21a432849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x11e23445883) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x13a2540e815)) (.fork (leaf 0x1622bc568a9) (leaf 0x1696cb29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ca1a432863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1762744d893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x7)) (.fork (leaf 0x1622b45282d) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a23346584d)) (.fork (leaf 0xe21bc35867) (leaf 0x124818))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1181ef)) (.fork (leaf 0x1822844e899) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1f23646a859)) (.fork (leaf 0x15e27c4788b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2d4598a5) (leaf 0x1548f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15687c)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63746d8cb)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba344668c5)) (.fork (leaf 0x1de1bc35867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1822844e821) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023045f8a1)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b62744d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b635469853)) (.fork (leaf 0x1021e43a839) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x6704e)) (.fork (leaf 0x15a2944682d) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1021842f851) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2744a815) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfa1d439865) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x112a23)) (.fork (leaf 0x1722a453889) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ce35c678c7)) (.fork (leaf 0xda1ac3182b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23a472869)) (.fork (leaf 0x1be2844f88f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c4b857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 61 0 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x63e)) (leaf 0x1722d44c839)) (.fork (leaf 0xc21742681d) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a22c448889) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be344678c7)) (.fork (leaf 0xea1cc31853) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1aa334628c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba35462855)) (.fork (leaf 0x18622c41803) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12222408809)) (.fork (leaf 0x15e29c4782f) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a2d45689d)) (.fork (leaf 0xd619c31843) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e639c718c3)) (.fork (leaf 0x1722644a889) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e234467851)) (.fork (leaf 0xf21dc39867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x2023fc60881)) (.fork (leaf 0x1762bc5582b) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0xda1ac3282d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1e23bc738af)) (.fork (leaf 0x1c22844f89d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1b235c64859)) (.fork (leaf 0x10f18d) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(finish h)⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x18ff1862e)) (leaf 0x1ea2f45a835)) (.fork (leaf 0x1b21842c857) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x14224447889) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3346284d)) (.fork (leaf 0x108a0f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x1f63cc59873)) (.fork (leaf 0x1c62cc51883) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x19631c61883)) (.fork (leaf 0x1ce1bc33863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e636c698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2402803004003004)) (.fork (leaf 0x1de2fc588af) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xce19431823) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21d432835) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2b4558a3) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a232462889)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xced96242))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1da394668ad)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2744888d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4568a9) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 63 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17a2ec5583b)) (.fork (leaf 0xc217c2b81f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1aa2644a893) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1de33c6584f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12789e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca35462845)) (.fork (leaf 0x1d21a433829) (leaf 0xc758723e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19226444809) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd219431845) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1cc2b837) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x5)) (.fork (leaf 0x1da2b45582d) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x10f1cb)) (.fork (leaf 0xfa1b42682d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x1822844f821) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1b235464859)) (.fork (leaf 0x19e27c4888f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xbe15c27847)) (.fork (leaf 0x1722d459895) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15787e)) (leaf 0x17a2d452895)) (.fork (leaf 0xb215c2a819) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f637c6d89b)) (.fork (leaf 0x11018f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1da3446688d)) (.fork (leaf 0x1de1bc3584f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63cc718b3)) (.fork (leaf 0x16629451883) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x18e31461883)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239c63867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x73066)) (.fork (leaf 0x1622bc558a7) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ae2644b893) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea1cc32835) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722c454889) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x19231c62889)) (.fork (leaf 0xd618c2582b) (leaf 0x121892))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17e27c4b81f) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15a2744688b) (leaf 0x130830))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c457891) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0xfa1742a81d) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ba3544e85d)) (.fork (leaf 0x16625c49883) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1de3446784f)) (.fork (leaf 0x1e61dc39863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1131a5) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa334648c5)) (.fork (leaf 0xd219c32849) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x13224444809) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1822fc5d89f)) (.fork (leaf 0xe619c31823) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b22e44c889) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc39857) (leaf 0x12a824))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x2023e460881)) (.fork (leaf 0x1da2f4568ab) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b633c658c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de39c678af)) (.fork (leaf 0x14227c4c821) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13e2444788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1722d41c835)) (.fork (leaf 0x10f1b3) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2b9)) (leaf 0x1822e45a899)) (.fork (leaf 0x1b21642b819) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16224446889) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1021c436831) (leaf 0x12681c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce1bc33847) (leaf 0x11e80c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2844e895) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3646a895)) (.fork (leaf 0x2022043c841) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11620c05803)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1c61ac32863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ce39471863)) (.fork (leaf 0x1422644b889) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1d42a835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762b45588b) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1d234464889)) (.fork (leaf 0xe21b43584d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x10210418821) (leaf 0x10e1ed)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2744680d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xee19c1b827)) (.fork (leaf 0x1762d459893) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(start h 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xfe17c2b81f) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x16a2744c895) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1de33c6384f)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1101a7) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ce35c648c7)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x120810))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c4b88f) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1b235c63897)) (.fork (leaf 0x15623445883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc56891) (leaf 0x14e86c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1ca19431845) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1762744d88b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ae35469853)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x4e01c)) (.fork (leaf 0x1da2c45688d) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba3346584d)) (.fork (leaf 0xe21bc3582f) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023c4768d1)) (.fork (leaf 0x1422744c821) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x19e2bc4788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2d459835) (leaf 0x181efc2a8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e0c3db8c3b0f610fce2328b8f08b211d45c68b3707e5104e0928127053910362bb80a304a110265f7881a87f32ce429d43f78aee14ca1f9c8b3156229ea1f6c97912fa0a221f5c53307c70ef41dd828687c309645ef825487bb25345c3424d971226bc12689b2876f0ee41db828687af0e341c9829c87a7405c81342e385c63a021e8c2e31cfd0f3e1718e7c87970b8c73d43c985c639e2168c2d11b310f1e1688d9687870b446ca43b385a2364a1d7c2d11b2105e60bc8d8a873b05e46c4439782f2361a1bdc1791b090dde0bc8d8285b30b646b6437185b235aa1b4c2d91ad10d9616c8d6686c30b646b2435f801635721a8c2f91a090d3617c8d0286970be4680434585f233fa197c2e119c50b9e1738cd2865b0b9c66842e985d2331217dc2e919850b7665a82fb05ba329a195c2fb19450ca65be860a864f2de42f1431796f60c5a180cb77060105ee5bd817a864b288c5c542ff85fe22dc5c64323814a10ec08b432197061edc61287b4863f2e0c281850f171e0c7639a87b486372e344588ab114f90c4e4588ab111c50c1e154863d130a18ca176ce931d2a0b964648313170d0b8e73a80011ced0b7e0fb8b828053045c014811c85b7336c66e80918c8e02445c442d99ac20aac6b141799afe36040bbc1770e7205e45c7417782ee2e0a16bcd6f17b235c2168cd8d0576363a068c68501a22e12083cd4d1a96347c5e88d208203040469b400b8016351c69b814100160bcc17c8d47020e33d46828d1700160be41708d47020e35246968d2f1a3e34846898d03060e33ca0a0cd09179e342a083cd3719d62f0c676400b8636041c17c8d0705e633e41768ce905ce33640a082d705b20b6c16f82d1001640948118c688017002c63b42d185a2321216fc2e3191d0b6e16f8c9c85b30b6c65642d785ae32f20a0c2e51995041e17c82f305c20b9c1748d1b1a3a34246858d0519ea33dc6758ce519a6331408382dd05b232946538ca1192a05046494107996a32bc083431b85f20bcc1708d311a66347c69083051a2e341467b830799c6336c5dd8cdc860b348468f8d091796342a17dc2fb19220a9464942fb85b2325217cccfb055e33f2179c2e105da339a170c2f305f20b8416e82d9196e32e46588ca5194e328464a813f19250be61748cc685e70b9c66a42ed85da0ba41728cc885db0b9c66b42e9997e000c66042e7999a0aa466742e585ae0b8465d42d785b60b5c65542db85be0b6c64d42df85c60b7c64642e385c60b94811902118cd0b960058c7485c70b4464142e185ae0b7465442d785b60b5c64c42db85be0b6c64542df85be0b84810901f18c90b860058c7285bf0b4464042dd85ae0b6464b42d785b60b5c64442db85b60b7480f901d18c50b760058c7085b70b4463f42d985ae321c16c82db2036406462f42db801631b216cc2d118f50b5e16b82d9203a406c63042d9801631ba16bcc7d05a32dec63c400b96ee31aa004c0091836002a166c0091832002a163c009182e002a15fc009182a002a15ec0091816002a003c00917e2002a002c005175a001a15dc0051756001a157c0051752001a001c005174e001a000c001174a000a155c0011746000a154c0011742000a152c001173e000a14fcb7d16f22e6214ecb7b16ee2e5a144cb7916fa2e52143cb7716f62e4a141c00b16ea0022140c00b16e2002213fc00b16da002213ec00b16ce002213cc00b16ca0022138cb5f001509b65a5800a84d7294c0054267949e002a127c8dd000d093646c80068497235c003424991aa001a123c8d3000d08e64688006846f227400142339132000a117c893000508ae444800a843f221c005421d910a002a10dc753000d08363a8800683ff1d3c00341f98e96001a0f2c747000d07863a28006839b1d0c00341cb8e2e000a0e3c71100050716387800283831c3400141bf8e16000a0d9c66f000d06be3368006835319ac00341a18cd2001a0cac667000d064e33280068323198c003418f8cbe001a0c6c65d000d062e3188002831318b400141878c4e001a0c2c625000d060e311800682e3188400341618c3e001a0aac61d000d053e30d8006829b1864003414b8c2e001a0a4c615000d051e2e28002828b170c00141438b82000a0a0c5bd000504fe2dd8002827b001c2dc80048277001c2db80048273001c2da8004826f001c2d98004826b001c2d880048247001c2d78004821f000c2d68000820b000c2d4800081c3000c2d3800081b7000c2d2800081b3000c2d1800081ab165400440d38a36002205dc44b001102e62248008816f111400440b5865a0012059c329000902c61928004815f0c8c00240ad86420012055c31f000902a618e8004812b0c6c002408985ae002203fc18b000901de0c4800480eb061c0024073830a0012038c183000901be0a6800080db051c000406b81760012034c0b90009019e05b800480cb02d4002406381620012030c0ad0009017e055800480bb02a4002405580ee0002029c0750001011e0388000807701bc002402d80da0012015c065000900a602f8004804f00b4000402580560002011c025000100860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xe261c48b8687030e045c3453594ee2e321b4c53517210a5614a8b84852f0a5c5c2434b855218ca174c84d17090026004859682830da40a08d551a9a352c1a581411aaa041c6a58d4d1aae1ba469b8d3b1a4a0ba468480d11a150d2e5bf812c8283189c1a58d3702821964313865705d2349c68683450c060b6c19682fb0c2e0cac64f8bb3194119663138b7f1a42349432b82e88283347c692814105d1195e68480c51a15192e162829a86770cec19e82868c932dfc42b8645089d191e5c181b102de0b7a31cc2cf009e045a318cdcf0f86374222ec45d050d171e15288e90bfe171a317cb830f760c72316cb83084207843df829e8c5727c44fc8b9c8c2f185c659434b869634fa303c6071fdd18a63038fec8c4f0d2c6a042db85b6337a301c60319dd189610487d31705188e01e803b06ad188605282cf04a1187e3d78b828c3b3b9c1ca8ee88c373cac4ef8f2c815f0d5405783568c331f4410b829f000a0a722f2ce5b05923962287ce2d1c123842283cee712ba3ba2254c9f3173903c65bf80f3178e03c2225c50f170e2bc42838b8e870b0c44254435f86ba2ec41ac434d8a0a0cba0fec1fd17050cbe26c8bfb09a10c164ed89d717390be64bf844b17210bce5bf80fb176203da170cb85034e0a8414b42d98a1a067426e42d596b61792164c2c905aa21dc5c142c985922e1216bcb85054e147a168c533172105e60d3851e8243059415881d082370e145c34101854a171a07fc98513020a2206bc11b17820482005c2d70c320b440bc82e71afa0b641a6832f00160b8417982f91aba352c6af8d09060a03fc6858d091a9a352c66d8cdd01ae1a6c5bf40ff99c633dc0808d091a9633ac07f41019a0a33cc6818d191a5a04046a1432f865e344c1af81071a510d361af8107069a34b46a2800b1abd18660d68da685af36e46db861905ae36a230cc2e71af20e741e38371835a3692173c3710c320d2c6a282e7069a34ba30ccd5b069634fc69b8d591a9a2f4c6a5434b85ce34ac694830505d30b7468742e785ba0cbc68a42dd8696186430d82e705d2185c16e461b85b6338230cc60319e1185e65780591961185673380071cd1184e75080051d45182e5c58eaf067e3ac2304cf5b08823d6227ccfbf09f23f02303cfeb0aaa3fa2302d007059a40221a8d00f001240421a6c32f1a320d4430182f319e90cbe1a6860505b60cba302c60319e50b6e66d82db16fe023c66e41ad9b3606b46ce42ed9d2a0bb45c783151d25180e67580a719d917de6a58d4d0e0a1bfc14f45ef9dc23bcc77a8ee71dd23b6c5ff8ed08bd7173c35845e3853e0abc14e45e1861a0cec17545dd8e6a1eca2ecc63f1035172e0bb80a704a1061e5c187b103c2061c14f45c5971a29f46238a7e8b8726b45c441e19706159c0f087b08b830eb41d1829c8b7f166c04e829c8b7b3cac79684f313f62e222ddc217039d16e612a825100ea05ea2dbc539172102ae1fd80ab080116d602883808b67261c5c545558aaa2e422d8c6e3053d16be5cd82c104ba09522d6c4ef0346134a2d5c6b716fd16a65de82408b4f097c0af824280b705cc128405980b601645c140c9818e032414345a588e611c414344ed89c213b45cd45a392de25d414f433f91e60cfc5c345a1971226cc62389b48b3f26bc5c4454d8a9a116429f459d94f22e322cdc25104aa01d42ccc2610539165638087031739164e5598aaf155a2ac414f86fb0b231bf45ce458d9f3e2ad47d0458b887a0ff42c3c9f713fa0a7a2c2cb8b186a285a2c1c9f713e627f414f85718f962e722b6c23d177209022b3c7ad1705159626c8bfd09a50a665c282cb03320a6202dc05b0c0e2e1a185c30b08320ff22b1c5770a7d15863838709173912ce31d86b083ef2e0c5c384b30a1a12441c081f7015201cc14e455d91d60a222adcff10afe3fca2acc73705110e2e281838a8aaf0efc5c586770a21154634f86de87070e0c5c345439baa37a229bce1d04ca387a298c757081d0e2e188838a8a5f2e143ac884c8a57119428184d08a5326dc5c4447f88b211fa241c8c715de120a290c4650a0a134228fc29117091476390871889c725ac271431f8a1a0c7a28dcfd3057e3f5228cc735053d145e0c681930dbd14464738a1689e73cac2088f2c89d33e7c7d08ac3158a0a7a271c6e714ad131e1d8853889832efc08d44bf9e0a3c5a25ecf65057a3d9a258cff5096112ee23285328973300c29d44b3970e14341c142c7858e3ffa258c2c71ff912be5578aad173912b633b86b28927114c24944ab954a2e3a253c6710c651296393829e8937154c29c44998fba1c6224ac5530a71124e5c8857508fd12465c1850d03f5123e4a88c25129d12364f48b9c858f3fe41638ffa89171eb461e87ae890f255c4ac8b9c85cb0b945c7447f88fe2e42241cb87129231344a3448196fe216c23c429385262e12222c445171111fe2a7853a851f0a3c5c2447d970e0e1c5fc8382870f0e1c5c3447b8a6e2e4223ccb7f144a1a0c3584331866a0cc41434475970605d428282de88630ce4218440f97061cdc3d6440b881e102c14e41fb83f62e0a22bc94b1892253a22ac95b12aa0a7a227c6b516fd1136232844b8aea14ca224ca3314762e7221ec9d90879111e50f8a191739111612689b3087b277414f44358d722dfa218c337050d109604f82508843) (ReplayFast.packedGroup 6 0x199204ec261013a094a3bacb890c7a2cdc3b84773971a2cdc45a86b48a3b1d7428e4771971222d438f476f96fe1904370844e8edb296c52e82888ec322a435c474d94b61d323abc151050d1d565588ab3053d00064548000812302445bf4753840a1d4601e86ca8e9f095c5e282588e9b22ac000445d89a62fa426d445b88b61172175c30f05d51d2e5c885530b6d126e24d8b908e932e442bb85328e8f2dfc158808101e51d16100820508151d0e0b7866488df11bc23682868e83073c5f081d08e7f0804102829c8b2b028c04085948e7b0ac439dc15703a11ce601a81b70cbd1cc6344834a8e5f288c2168b888e5b288c50e8a2116fe13bc01f83568e4b3cd479b84f31e3e3c24787471f971228742cf471b971e15f40b984a28ddb3b0476b460b9d823b722f2c5e50c151bae7118e388dcf388c71f45af8b5e383232dcdf91c1918666fc8e12875f0ebc6f441ad835a371a1e4cdad1b8d0dee0d68dc0865b36b46e042ed85da0cb41bd83c91d150bb61768ec2865b185c19686ed1ca1185e30286eb1c75181630186e71c49180e2d786171c1d16be2d786051bf516be1d786031bd5138e2a585450b5d0ebe1bb83af1bad0dde0d683771b8506b61b081ad1b5d00be007800d054a0144198802e857b28a415e84e28c23110452445e3875a25844b483a30bc5183e3e4820f0c3112663b18a5d05561cdc39184988bdb220c2f64607949a18422c4cb47140116065ae8a4a8a372d7441644f996ba1cfa221cb5d0cb50e765ae860e8633110c18c417f8b0205fa0bec58902f90b7616e839c85f70b7469d82fb0a36354a1b0c2dd06c213e469e446b88d6181a38ccf9b1f5d1c5e7ce8fac8e2b3e6c7d647139ef63e32388cf7b1f151c3e7a483ce8e1b3ca479d470b9e4e3cea384cf291e711c1e7938f388e0b3c1478c46fd9e0e3c5a37ccee31ded1bde7728ef68deb3b9477c46f387863b32171ce4505c51bc672382e28ddf386471746299c3638c230acdf11c09002e0058de2878f002c6f0439d9a760d8216ec39d05ba34421cecd0d1a4d0d46800835086e3400480241418282372a195c1411b91002e0a0800b1b990b9e1958db0828318541b883c7073a05041738d7a8c2b0cac6da4613865636ca1a8d00306a10b1e7fb82c68c0f3f9430346099fc218a2235cfbb08d50f467db83d0879f3d5c1e743cb9eaa0f2a25ecf53097a18247af44bd897a3daa1e1ce9107850ece74783b2872f3a341cb460b9d120dea176c3c90c16184c74382ed1d2d184e3098ea48c17182c75942e39cae0b8a1b2ce5506c90d1672983448bcb393c19643c98dda0f2430a8e4d0bca397230ac6151cd51bb671b86eb9c421b9e70586179bee18166f386039ba60ebe6df8377835a36aa1b0cd5105f506b628d81ad075e0ddc6b98d4f06c106b60d68d9e8a3734e427ccd0d1a450b6e65082da87a7327c16d435187a60d44302900c86a30d4480a43d387a613e4302900a89f30d44809446b88d63f4427c8fc688d7146c7ed43d187a23f3c27c8fc487a3146c7ec43cf879e18247b143cf897a3dba1e5c3cb0c123d821e5c4bd1ed90f0e1e183cb05da3a7a1e5c6131d590f0e3058eba87670ecc1e182ed1d390f0e3098eaa8767182c75c4397872e0ecc1768e9a8767184c75443978c163ada1bdc37b072e0bb474c43978c263a9a1bdc60b1d690b8e171837b0bca39921bdc6151ce50d961e883650bca398a1b2c6151ce10d161e783450bca39821a2c6151cdd0cb61e5832d0bca397a196c6151cd90cae19583c3028235dc1cb432b835a368a17dc2fb07660dec1b28d7485f706b46d042db868a180c16d832d05f60cac30b445f88d62e3c22f8a5f17191b967e4844b1f951b767a78f4d0dba3d342168f4e8dbb0c945c4457193b6275c2b8843c8b0727ec2c143eb972215cc1f54637972215dc1f540798552027c03c4151855606c40b7815089533cac79685bd0951000600088ef1186227a16bcb85034e0b5a319c2a90c6e18ca2eecb830f76177236dc2a9010201e21c2cb8f0ae60e122f0c0010bc11b6615480bf013e01e22d4c25f02be16a42d345bb807a16ea28ec2ab0a391b5e15480a300f1165615480788b272ab455785950b2512ce5bf867b0965120e2418b868a6314c45c144a78552129a36ac2c910fd0efe5c883bf07ed0c4e0028312889b11345c846d38d2e1f7c18346cf880a2f041ff46b396fe1acc61484348d97074c5ea81d48983130408f448f891e2e1a05ec2af01791b263d88b828d8f1edc5c1453b8a762e42299c533172114f629e8b908947128c5c746c18f662e0a35ec7b517050f961f28b888d73000444f46b7857e2c1235aca7b17191ac65508b8e8d5f2aa45c746a795462e3a351c00511c51a8654f8b8e8d3f2a9c5c7458f928e2e1a166c2cd0b1d03de07b8b7e8d371ac45bf46958d5e2dfa349c6b316fd1a164da8b888cf326c45c4417b82ee05ea339c17716fa1cf2175c00105d519560538b7d0ca919c64d98b888cdf0af452b445788ae2e1a336c951170d19ae4a78b868cd325245c3466792962e1a244c48917191996155815087cf0f9c5c443e987d22e22331c2bb0ea91986154807881f703ec5bf40f381e62dfa07ac0f516fd03e607c8b7e8cbf0a94017465d942e2e2a291c2bf0a45196615587188caf29f45c6462794fe2e322cbca811719))) (q (ReplayFast.packedGroup 6 0x2dfa059c0b3053924fe7088e2692672dfc690878492630f44401c8bb100517be2f7889283b708140ed487b90f62e2241bc413106d166612f8598925f2e0c39a8aef0c3e30fc3604929931a2644144491d837a003419c803512390e0e1d885770a99046e5c3811b17ee0e0a233c0cf0cbd0bae23382ea923b0a1c064865e8eb717fc3ad891b8b9e04022e3c75b0b8d08560ab81da8423084410a8b9a923302843304917817e03041434915884e2e6a311c0af0c460a72487cf351f523d147cb83cb121b22ec7c3490b814a2382484c1a311b9241e5f983e891ff190414f44b5896a2ad45c748fd8d321a5c14448f7811a023c38f48f3822e2f1c08c48e582ca14d2471c2e50d9d23862008bf707fd056e0ac815b0d691a9e05486ce8c6723845c64491971e1abc61d86a683ef0294200404d970607dc5c38b83009a14341c1803b092106365c4818d0c65024642b86450d35023e047809091bb13bc46e4887910e000c14e48e18d6a30dc2cb48df8006106414e48dd807e074246dc9f7053d236605880b306bd235e46286b8890728e424148d584ae2efc12948d382ae0ac411d41f780ae07da468c42b0f6d1d86475876091230b24052825089032dfc2ed848090e3029408c402990e200a4055829c8fdb3b445c38eef1de2141c75e86ec8d171a2c3f64871824a026c08e42fb970621c417d43f787ee2e4210bcdcf1ba2083c10b829c90f310ec05283fa8b631b842d8407f83a201fc0e9412b85ea0d72094c12902562e6a3a5cb9110f211cc3a548799722154c29d474b876e1d2a3c2c36111091d7e346875f0bfa1e12432c35317f60d6a402c55307c91ff615d829e8dcb28a45188b9c87a72e2443c8678875f19d4174437b87a636ec5bf88651a420dec5c18543111a0eba36ec6e50dba224477a8f031dde2012173c3d31b7a2e0c6d4886105ce37146ec470f8dca1ff2309c6dd0e1d12f636e84bc8bcb0f4c30942ed901a179216dc3d3101a0b6c1768edc872f20341cb460587a60b6c3028e3e876720341d946f3901a1bca195c3d30655233e1e982e6835b0b6c1e981ac82830f4c0a045af87a60b6c2d7460387a60b6c30148cd85b60f4c1bd461787a60b6c30b48cb85b60f4c3028e3891930f4c16d83ae86ef0f4c16d837686c30f4c16d8360820f0f4c16d81068c2b002c30a446b8dca11aa1e8c6e507a11c4e44887128e23224438843cb8dba0f2a1e7c6dd1e960f3a460c8911eed22ee4488f788cf719ec33f8288917305cc332430f861e0fea0ddc1bb037a0a1a413c5371c5520964138825053d0c565c7829f0eaa22f425542e5862a0b9245bc0f9175e03da456c679188619c2452cee70bc63ba243dca2110f5228e5c3860115de163a20dc2c907c1105620a841b173514e65c885770a711ba66a686e91a9522865c281b505860a5a44fcb85058a030c14a489d89de069c44dc4d31822135244cc72f0cb90e461c783911735225e046808f0b3d03d65bf80f5177203e244ac4ef033a135a121c08704c2090a449cb870c3a3bca25bc61d1ddd0f1e55a84b7171d002e1e983c7001621846dd400b8656002a448cf7108be3dca1e9cd6f02ca35c216dc3d300860b6a418cb8501860b2c418488f8a06137223ec4550b4611f2446c6311b51222e5c783110a06128a444cb890c8627f42e14887959a2b2c14f40b7817202dc2004299970a030c14c48859a9a04b46a5424984921a7a441ca41170d1a3e345868f051121fe028887d8066197a371c6e316fd0bfe5c482ff10f719142cf4879985214a234ac24f049619e2147cb85036a0b2c147442d885a28bc5c44185806e197a0b8c18502e21a52245c48b170521de5c187bb0e6a187a04bc0971025092612486a090df2e1415381a7052521ae27384d2900b3c0478a8f23100921a63dd829e85f71ef436442dd8c6236f4196410785ba041c17d486587a6010416d48639d8a3b6a430cdcf0412374242ecf2b083e3cb22bec57d06220fec604840690b315c43378b9c90a32e0c39a869f041a1af2427cf831f29213605281169097373c3e88dd0908b058c11d45879e56161c796418d83220634338483d8366065433848398a5206842cf4837813202f2418cb85054e0664149482d9b9e1f246e848299c3a209470f4821829a1af2402c70d0e4a1c3c7a287110796201240fc6590511205e7918f34902701ec33048119e6a3d12406ce8305fa3a12405c50309b52026162828e900b1c547bc87fd10073e1c3ffcf971f511ff623583d1058e18241b884b106a10a665c282a705311fee6fe8e108ff318f41a547f78c8626e23facb85051e2f8c14a45cd8b9a0402371c5d70dc616aa3f9c4e70ac91fc62a983688fdf2e2445a8b370b3d1fb6329834a8fd72dfc32288670d351fa62be81750c411f9e5c486430ee11f960c281710d251f8e4b3896517391f8642a852e8fb7112c26a42fd85fe0bf45c447d9889614342c747b789de00fc1aa47b584a62f7412a47b385121e5c08047b183a62f5c0ec47af8896140c2c747ad88be1e523d1cb910aee0b423cfcb910aee126a3cec5550b6d1e6e2e881008f33097c0b5874e8f2f1d943b182888f2b11745c1876709a51e4e0d182868f232dfc2c987550baa1aca3c7cb8315d21f04364478985860a6a11cc58f0cce08e40c3475d8ebe1d7414447858ba604023bbc157032e) (q (ReplayFast.packedGroup 6 0x10e621c8008953b22d451d415382a6199254cced1129a3b4a54ace170a1d10d62278c1f08691d0e0ac8742951b2e244bb8a210ce12a2e277845c904f382470a882695133b9c1ca8ee8950f00f41ab4a85921a3e5a540c8ef11e20a2253fc4470a5129f65c68ab10b2d29ee5c282c501a20a523c9c1ab0f2529e637582ec8feb2e1416280d10fe929de14380c907c61b5a534c0430d350e261998391173613f41c4475b8d0223c43ad4a67970e2bbc45e88f10bfe0f72532cb8d156218ca531c8bd07b929862018bc50809297e529821712a2230252ccdf50a6e37f449f4a57858a069c15380c305350dde5298d37110a0dda52ac28912521ae2499c5770c4105760ae815086c3294c1b0893294a7342468580c494a337fc7088794898f15dc26349f1814a27c2527c9911dbd29365c48a2b0c8a170a525c5770762126a524c0a307f5291e3ee87df0511290e22c880c84eb0f5c13a83908dd32e242e18c550cf10d861b081070dd234da51dcb89143a14a251ac1a7146713bc26a4789836a1e2234fc4ab18961a7a0bccb85054205e45c24385883227dc1c2479b8bfe1a043cd4a319dce17047744897868a389c71e472f9dce03ee2e98ee881eb2dfc07a80fb0e5e225a517c37306da0d621b2ca2106c926be02c805107b90d9632289b8868b1c4c1a242e38e2618a470b82e31c561bcc72086f906ca12fc4c887071dbe259c77987151e0626bc38742ed8e260bb23fec71306c91bc638986f089471c4c17143858ffa0a7203bcb8f06220e1403b84a2945b2e1c520823894532e14151851e8a9315241664a2787c611ea1dac3b5130e2e22511c46509ad287e27384d690070a843c446fd9d8a3b842f786f51e061bf478987071e46259c79a87150796200c38745ef9dc217ba36dc3bd01421b6a50dc61b1e3527462fd89d092e72e0c2fc89728d6315e42ba86b0943321b43644a0f89de069c2694a09941e3164504497b970623c44bd4a179706180443981e0942b3b9c4b48ee88f2b14dc71344b589de1e521e3c3c70969284e2a582cc941f267c4ce8534941b23c42ff858e9413267c4ce859c8d432e3c3508c590d61280e5c58a1d11ce1612500c5f912d219a2405c80b17ca14aa4fdcb8b143a27ba491c5f90f7e1b2247fc923030d221e3978a1d0f6d1f0647f8b888f7b1ef43e08448896b12d444349f9810e03f2074c2c504aa01d412840e781ce03a41aa48ff91fe11124aec08712b922ee5c489d9117527d627781a70ac927c6162825092c702644b149ef971628e428849ed84c609745cd49e984be05b446a45a39dce168c77449e781862dfa179cb7f024a0bca4f1c2c50fe925be130808712dd1c0637d870109d11c4e72582b51c910506389814113aa37120a0c1411bb927566e78dd11b7a2fb46dd49d39dfa3bec1da85b31711274633f879a860f19f418349cb971a1cac45a89c98a6a31642ce418383060a7a234c469117126ee22585030d3d26de47685cc936b08b429d47f197220edc3f8480b88ca202a4d9ca0f05d126c60d5887e8d6b2dfc215803f01e11a265c686b5188a189a23fc47f172102f6344868d0511022e10382031735019631d834a80c70a742cc808b00bb018c032805d017926be7898fa91e463e5c79a83cb121926b66d483c91bb2376c4308dbb06590a461488b8493532e241928670901320245c248a7914e03fc35c49a782be083c0eb448d93c6123211dc08d047522ee45983d28a3f2e1428f8bcd052d20365c8854f128d18a63148e091c291c462d285328c271a4c0c9869a84db167413686568a632e0c57785308787184c1e143cf879e0f0a1cbc3cf0e210d161a2839686570cac6ee47138282377a1e1c8bb0e250ece1d9880d07863b3a4d2c3b31d9526461d98ec892f313cc5c485870f9e1f2c2544837826a25e2093c01f106d03e65bf8127122e03e2428c851171d262e515898a875f2e1443983ae90ff030443f47e18fc22e12398c7df0c7a1cc2000ca5b00011ce619c87388337013c0cd468b93221a2a2e9c9610b8225a43fe45c78ba6171a456c8ad171126663ef864d0c6a1cc23a6c9810e99265e2aa85b686030bf418043c98bca0f224cac0d31735263e066866093171914343c8b5166e26e2149c465171d032e5c5865d0b0a0a4c34380cb16fd2626218898389ca134a1e5cf45079525fe300856692f325e45c644f789ee0b324bdc5ff047125e63aa87290d6925d639186588493092414f44a78c76129a4b9c7bf0d810f8616283e092df0a8c11f446188c2118c143496b854208fa068c0cd019e0a1a062c0c501a22dfa08ec11d176e047a4b3c6130e21066e060819b10f925961d383ab173523061bb88c90a8621846dd405d80ba018411f42f396fe021c17944bd9e6223047a084bc80cf007c00c859901321ed2032c06500d608fa031c06300ce08fa4b1c01f00320b142cd45ab96fe113c60e85aa90d31efc434495d803e007400c8599106d25466a68d4b0261253e2d886de902320441e543ab9dce0eac77443a79dd20e9c773494d9dce2ffc774494b930e0ec45c4489589de22524a4c3b117111576476855c912b135c44a87671705251e5c88369180a14ea333cb8714821804333494183b22ed40eb46ff825a1bfc5bf47858f0a1a1c68581071a6e1ba40618d1f06c11e165bf8d21018a342c3c248b7916e) (ReplayFast.packedGroup 6 0x2aec2c84b739c1229425a3c177112129be21e87550c8226e2302cb470b3105565bf80910c9205543024a69971e1684537863b14d125ae21e875516e60a7a302cb3715a116a621e85a11176023c320855512d60a7c0028598868b18141a2409181222dfa031c5a90aa6018a340c5770f3119f633e868105112e860a28288852f2e141508296908b153c4224b9f8e0e3c8c5ccc9671e6a2e5e1e58b959f1e2e3c5c68f7d0b1a1ffa5c9c9dd0d092e062a1861896fb0c9421585a086cb2cdc1b24b7b8b1a156a5bcc5fb0acd29c609680d694df29bc5384b7796ea16824e7c9cf139a1a825bac9c1138a1a825b9c8bf11661a8a173c2e7156d2dc670e82e2935b26b455b4abd9de22af25b7cab5180e262a5b6cd4d0266352a544cb871e362a2436e4b6b88762d02202ca210c8a2cdc455887b13720ec42024b698bf21b02551c0cf15452d9e10b86ea85970b2c14d406580ca0a22375c6eb05d9101660384048c232cdc5c645818b0218423d8c7b103b205942ce4743971e2ac445e86ae832f065c3a14b6583c6094208bc2cf022d19560c786548a2b029416788f282ff14540bf817a96c700dc1ac4b61827a04dc09d831496a32c4407d432980b20ca2375cb2d0dd51bf668f8da916a2150c00286fc942b3b9c7748a1515852bae46188a28d372bac34d494d9b522e0c6de886100d51fb655e894d0fd92d7e76d8b4896bb14dc713441d9e563cb420b841d173502ce01f80b296b70d8443f8d1e96b336f40f98dba8ea30f2c5948f34883f39043fe421184221d4456e4385883e0e12187c573050e0f8c1874b559bb22ada5a8cd1f16fe36a42a18713105a17da5a0c3bd16812d3e04d841f07f92d360ab88b89697183c6e84a49877a29225a4ceef15790dce1b6837306bd2d1e1cf89ec968b233c0a08ab91c06209a035c32d0a850186030806b11c10cfe19f8b8a922b0e4448a835a9687109c1ad42119e563cb456e841d082e08425a0c0a107f52cfe0b7862081f73b7c37a84bf1d7a3c6c762855b1db63cac79686dd13fa3b9c76f86f5097e3af478d8ec50ab63b6c42e80fb0db92cee11285b696273c6c45281691de61c1c10589671e261c547918b12847b08f45ea823e9637055c58d4b398a8637fa59ac0a70f690c5e05583fb05ca0c5a599c7b501561662597c87312fd2cb62a1865a96533cac796885d07092c9e1e585431e6a217410b4b259d8e3b6a1c2c9fd07092c8e32089fd0b412a7e54f82529643196c53c4b1f9dde2af478744b7896e2af258ec75509552c6e150819912812c665c38309071a0e1a58bc15f07ad2c566e78dd1042e0abc5664b13921e1c3a588ce3d068919862a18dff1c2101f603e8660942700f41c9835881d3029407448518ad215142db435d8566284a1adc35d176a0d6a30bc61705d9092642882488fff1c5448687ff0e1d29c6538852888c32e44230880c9247248c5c14b0f8bf21b22586c04f01821ce2585c0bd05122c262fe81008bc30e742f342f38bc20a1a01ac2f307ad00be01a802e960f029447942b7856e10cc5094b0581860a8c32549b78be226da581cb35165e2e72580c2890e63194c39841cb83962e3257fc56b0a8a14ea57ece1d04de387a3ccc7990b7d14c65c186010a612bee126829e95f322f44b086688b8722d42e14af78aaa22ea57ac44d171d2bce341880895e32e3414f875503f2171256ccdbb15b22e0a576ca410cb92bae0aa844e95d307b408b4ae58156166a571ca210d352b664668ad895c310f432085a095bf17fc0804ab58c8a2ad246fc0e311bd2b7642e829d15b73cac20c8f2c95b3150c4468712896f3b4c5c38ec71db612da46fc0df03a105a67958f2d10ba237c2c3415382d2054a53ecb8d116629f235cc8ab11861ae256ac65b042e150a569cb830f9224ba568caa5117722ec3e04acd8f921f4414f446982ae11a2565c1570cc901164558a46806300c40224ac99e56105c7964ac78d02174434d4ac5915621ea561c961053d2afe5c589771472197252fc0370cbe0dac1ac45e187c61782304c0e50f6d12c630484b0932b0d541ac80bb1329294e51089771181274e46386688a8f14241c845418a82151c5cd48c18cee28f432e46fd9bca297a2adc9d30ab61bf2389cde514a62302171c9d30ab60b8a36ec9d30ab61b721bdca531bca0dea387c55b0e1d0b6e6f28a530e260b6a302ca531bca1812382c9d30e0912fe4e984be835b294c0d645af94a637942d7460394a6379430148cd94a6233230bca531bca185a465ca531bca232a464ca531bca2322083ca53020d150e6f285428c2b379430a400b9bca002c6f88e06858f156c16344b18ab612c255ec9d31e012ae66f28dee956f37946f6420b93a63c0a044c391071a022410585be8bbf0ab410181d6885b177c216835c8bbf28ac2ef869a956b28ac3f74aaf8c8a215c24481550d35122642b864909121aca555cb87148a14f62fe858e84972e442a085690a7905c60b8843d053e092c3424045808a197a554c6750b621aea553c36b098129a62ac869e885b10b45344aa5971e1cd4559869e954700dc0174489808610b41aa415982b219920e5c1630a9e12220e2cb89171a22d40e2828901fe06243b841c5838a072c2ce47e1948e1f82550c17311211b9e3738344953f05dc2b344f59482280a059c4f503a100b6034802d0165)))) (q (q (ReplayFast.packedGroup 6 0x1164239847108be1f1c19f8fb109de112c70480b91da20b2c719836d09fe142c3a9835b1766132c277844b1f621f1c0448e0901720db40f981e903de1b2c01b840d0b490d6e79e8e0910c236a44678dbd1b8a2d5452c8b111d7a05046fa8e011c2a14dc715841f1322002c31486f31dbe1bd45c788c70c363f7c27783a51e1223441ed8d1f06aa0d8401b832d0e960d6c2bc8ab30d5d0e966d488cf028238047048e150a6e38ac20f8991001618a43798edf0dea3b142f7820b1db63df455b87090aee259c5ca83cb1e6a3c947878b491dce3ba41d185990f6a02921b6cebd1b52233c0a08df51c02385429b8e2b08be11c42398459059638cc20f8991001618a43798ed11dbe1bd45c788c70c360cfc2778b831b762a946e2836d065a3cf41ad436d820e0db45228d3686db041c1b08d371a3e180401f835f05620db4334435b9fbe2ad452c8b111d8a17bc105835b141a3c221adc5371efa37d455a8a5916223b142f78edb156e1c244b38b9507963cd4792835b1e1d0db603f85e286b72d2455e8ee71dd2285437683a3055e2d9a165c2a1048102e60448bb308e60cfc27784fd0a120df41b68a2f06f20d6c01b85a507c614e42bb80a3080e02e4271424181a2192a095c0d1059502267ef8bb308b23df426587c7171e16347c78da9119e05040058df51c0218a419f8fb11d7a2e1c769850d0c3a36ec6e280891e3604ac1968ab51bfa385c28786f30df2382429b806314b23c2425f80b71c663cf40d240b79d7a36a446781411c0214346dd8dc5099604ac1968ab51bfa385c28787fd13223b7c2bb85371e3618747ef84591efa02dc32d86e71d8a3b6c79e86dc834b36a446781411bea38046fe8e170a1e107c4c88edf001618a437986f9097e1b741718edb10ba2b6c7628217169502de2868dbb1b52132c095832d0a86084c0d2850909fa11cc2d283e3014614e4428854b0a8e2e6c05b835a847f0ec424a412b86c22d6c68f86db0b4902265c5833f170e112c3e38bb3099613f4286850900c63c247048dbb170613bc509861d1da63f7c22c845f1f623af415689911dbe3bcc55b80890c36187475e8da9119e05040058df51c0218a429b8e151c561bcc37c8f09097e1c245528dc5067e284c7be82a11e7a259c5ca83cb1e6a3c947878b491db63b14095832d156a2964373865b0a86212c109823f144216a211fcb7f06be2a9c1d289150a8a0902044ce3306ba2dfc01f835f05622a9c1d286cb00fe0f5c043823f0a4a1514044435d8c362e1c30e8ed31d7a36a44678141001637d470086290a6e382470a8e2b0de61be40318f09097e132c2868dbb055a264476f8ef3156e1c245c18fdf08b23df4239845f1f62112c510835d1e1236a44678dc51e4a3c3c2bb8b491db63b145888a5916aa2ad4425832d15a22d6c1f1879c86bb3cd41cb8b951e7a0f2a156c5371b52233c0a08df51c02382470a8e2b1b8a107c3fe8e3314b20a8455a832d02571e14325406389de284c28484fd07b6018c1ad835506ba0ab42a380370ad61d2a031c063071a0f6c0954bb3867e13bc26981ab0b5a0f8c3d14bb18dea12fc3838f8f1efa156c4b38b11172a29641e58b551e6a373c6e8882d1e46083c55b88a51de51f1e19f84ef1822134c0d585ad07d51f163e287c717392ebe5bf8a2b0ba2024224bc49d092e14ca5d6c10706c234dc69083af90ae0eba5d5c10706592ea632886de929f3bcc55b460f9b9e374441682171a6e183c0028601148a194433a8873129d2d7658a8b4b9622150c30c4aa78a9610cc27b41298a8a04a2353c6a71715144e1b38aa682ff05fc2894b4390fe1b6c1794af389322bca58bc031050d1a9e51c8a02805b074c03f808b03c6079c2b480d7082600b435346199bea37f430c8b5c95ff0ac411a88dc95e71d3447e4a3b9e4a3cd2109cdcf04263742301cdf50c0614dc53c4605943a28ec6158684874b09d45a189ec84eb27b41d2860484e709d41398390958f007c04c859a92df2d2c6e743c79f3e0f1c7d0491d9b9e2b346e848a78e52198a382c5f50d910906153896f162e0902087c8eb021e229a378c011001e24721d9c6f10765128e25183b28de71bc4379437189461bca163c2c706e1082e10587049573082c78a4ab784163c4a195c32b157105060a08ab88ffb390c3fe4ab59bb62ada1c4c389170d05c60b88b8892f725ec5c347118e222e42428c85117211ae652d86b895472b1c5bf48c191822e2a529caff1721292e0628af2941b292c5c8479b91da1e6a263c4c7172128065008b86941328245c649d18eca274247aca0d170d20de09c8836824f00740934463867e23d20cbc463032d23a65298b8a805f0304017475f956a2e2221ac43516fd1a7e34f8b8e8db702fc36d45f191d21d7a0d2c1a5154517362f885cc92e3020436c466f92e219ba0dfcb8d0e662e3c14f8755063606fc34f4733971e2acc399869e974f164c33784ae974b153c1b44ba396fe164c3aa864108692e66042807895d31c247928b9895870b3c0528ae9126501f6049807c91970e8c77448038332200a176c8cb05d910b62168b7e9583217c42984ae8ce706fc39486728847088c12b43db8852154c1ed842313da08f23fcc64f0ff12aee561896a885b10b41ac481196fe0db42168a2e8e03389c37345919e4a2042274cf9f1f422b047d084e90e02) (q (ReplayFast.packedGroup 6 0x10c59b85a1049a06bc13583850eaa0a7c56687290e6a2b4c33185ff10460c9c4ff85890bd1028e5bf80630c8a059c26480d30d0613bc42b842d14420244021835501762abc2448c11171e02242258b870a1a14241b1836706d60e545c18499016e2e3c24c845f16fe28843418155154a0f041ec842911d225ac21e86ff031e0d9436988ab05120a942d280a3023216dc160856b071102de2bb8405149216941528289064e161436985e704ce2d5c361858080c7059c6088b8f0b1a018c05b8ebd1b52233c0a0800b1bea380431485371c12385471586f301723b44265845908e630442388d1f06c20f247d88fdf141a3c247be8f8f1d7a3cf40bf8e33083e264407d83a316222e0c52c886116a9069601d8a0d1e123f7c29b85771e3611647be8c111f1e132c23984711b520f2475e8f3d014a05fc71981a5141a3c247ef853708b23df46088f8f1b520f240f48dbb035106965c18dbd10c207740f1832d16aa096c0d288cb0b3106a61968ab506b505fe1508240816f018c5bf8a2101a61a0c0448abe80c7059c6088b8f0b1a018c0b384cb099211cc608847116fe0d7471982a10481018e78d8fdf1da62e1c30e8ebd1b52233c0a0800b1bea38043148d1f06c20f242868dbb065a2ad46fe8e170a1e1bcc37c84c908b23df46088f8f1f623824031853714b23c2425f80b71c663cf40d2416796fe2884069868301123ec407784cd02ce024402184ef0285059e5bf8a211fbe0ccc5c38585148234dc51c8f1b1da23cf426683391b52347c1b083c91d7a233c0a0800b1bea38043148167169a0faa0b3cb8f1f1e16340bf8013159611844a38f7d0aa615142a58f090352055c6d488cf02823804277800b10c2059c28585df03ba2d541088965163625046fe8e3304422dc20d4cb831b760cb429b8ab50dfa37f430c8e170a1e1ff437989911c12083a0bfc33907c61d220a1c947046a08c40e840ef8b5a13bc26981ab07c61e8a069cb8502f2069c14b8bcc81930b1c1a8408997160b2c265808909de034c5bf803f0aee03242118b8281930b2c06481e91b7503266d488cf0282002c0698d2106c20f2404482cb18222e3c1be80ef15e60cfc5bf8887166e234447888ef148e1264540818d0c7a093448e8b551c0618a475e84ef08e211cc2658143054e032414d82c4828738cc1b88fb11fbe0d7c79e837302863b44784858d08b23df47c7832d168a150c20f8e09132229445a841439822117c2258143171e231c47888ef148e31445798a0107b5050e5c1814308e6023c58685a507c61b620a1cb0d059e1694206817716ed03be069833f16fe13bc1af82cb09962e1c1b3836301de36a40698d2106c20f245c3850d1b760cb455a82cb18222e3c044837d1706126419f8b7f1da6234444387b71fbe117c59b8fb108962a9470481430896117c2868b8318222a9430d8da9119e05040058e030c5213bc1af839506d618744688f091e7a00fc5c784591efa132c23984711d7a023c321812112d6385c287884b0de6150c37c84bf14a21ff44c88edf1de62adc3848967172a0f2c79a8f251e1e2d2476d8ec5162238cc3788a7682872df42cf88ab138a27044e386af0da62ab45ab8b5305121e5c1828571028e2862077c5771492169401740d386fa0b2c6088b8f099611cc0448b37067e13bc225864510ae28840a1803f0f6e23441af860901d603bc43d824d01a623740e9807f115605940bf8c11171e132c19f84ef0896143452f851307ae2e0c2d28873055e12641548acd05121e5c231417f970e23c4523840915fe15dc29c83e310fa079c5c1849915021b4c053825504a603540bf414394420df4341808910ae19141658c11171e132c22c845f067e13bc225848901222abc216804302860c9c1aa85e70bda110c27c851b11f20f344778811148e1254510868310ae19145c78b37118e0f6c1f9869f0d5e19cc59e8409103607940d4822b105512562bb849518a230445c784cb09de112c24c8a810da6063c32a860115f20a7c0f48ad30d9512562118b8288c7051c36444238d9607740f182570846089e11381d087e72cdc559875514de29d40d485d887b72e3c24c8aa515021fe455d43cd966e2e1c231836706c622ac2cf89b9106e0f341e0843d14c104866ff854302420fcc48e437d859611cc23887f4817315dc2778a2f06fa0de405c43a592ce1c945cb436d87c61d22165c33f09de134c0d585ad0c6d02e652480370b4902265d984591efa1f1c5c7858d1f1e36a44678141001637d470086291f623af47ef808901720b2c768836d10c214dc5068f0903d236f46e28b551bfa385c28783a5129a186437987fd1c12264432d86e71e7a03ea1d2c3611a3e1b6c58685a483d315dc265847309de07cc0f481ef0d9600dc2d283e3014614e412d8221167625021b6c7c7171e2ecc04480b905963b447ef84590b1a36a44678141001637d470086291f623af45c18dbb1b8a14dc5068f091c12385471586f306da38cc20f89911e7a0e8e76f8f1b1efa3e3c75e80fb17622c4442e8adb14b2085c5aa436d899611cc23882a10481083e76f86f5097e03ec373865b0a86373c6e8882d041e2c4a1adcebd1b52233c0a08df51c0237f470b850f083e264400586290de63c6c0d28ee71dd203ec1d18b5c859713bc1be8a2f06f200dc2d28577149102e60448bb30996) (ReplayFast.packedGroup 6 0x5fc7198b11134a1bdc25f818d0a0e2e3c2c68f8f1b762e0c320863b0f2e38243cd865b051229e439b8ec716c23b8448e86dd1db60b6c7688d4d127a164c255418d8e3e1a143ce83e31c12196c53c8ec71dc21b7476d8ed106f2251401b83fd0d9610644fb8ad3162a06320b3c001141a1e8c01a8155077a1dc431d87970f360a241558430823b02245bf802d005e2834784857708fe3df429b8063171e16346d488cf028236ec6e28d1f06c20cb455a8e031bea37f470b850f1fbe28742c28f3d001618a47d888b508962e1c7698bfd1c1229643fe83b302aa117c23884730996059c4d28edf0dea224c25f8ab7034a3c244498ab71efa14dc5c7858d1b7636a41b0832d1706287445a863b035226f478d8f230e1a259c08e8e3302fd06a67be8577171e3cb429487090f3a259c1f18b95054a0f2c79a8f231e36273c4e6873714a9069634289bd1e363c8c3868967023a38cc0bf418f876202e20c6c5f705b5059e5888e3302fd055607784ef09a503be0d581a30c6d039e5bf8ac11745018e05d8c1100c60faa05dc1a308d1028621883490e75018e19c8062805f2dfc0448683170600b450e844b11da23ac4738b870a062e3c050875f13162dbc24c80910512175c36980a7005e0ec42bb88e0814300b44738b870a12140c27e80891b7636a468f8361065a2dfc7d888b508960284238847308b2132c05d84591efa132c239847108be36a446781411b76371468f8361065a2ad47018df51bfa385c28788e7170e140c5c7858d1f1e3b4c19f8f3d16fe002c314844b0aaa3f7c073815513423c240778f1b087614dc29c817f07c638cc028841f0946382452c8b11134a3b7c37a8893097e2adc5448f231db61c34763896714f22e5458c8b270cb505565bf8dbb1b52347c1b0832d1e7a11c4239845901ce287445a868507621e7a05dc0bb02fe05546d488cf0282002c6dd8dc5156a380c3148df51bfa385c2878e33083e128c29b8f7d171e16344738ed31e7a268c784816717062e3c47588ed0c760a2439b8b7482cf3c6c7048a591622269476f86f5112612fc55b8f230e1a259c08e8fde82ab1c7c2a988b5098e1c7a05dca9d141902865bf88b502aa00d40b38b8f11ce2e1c47588ed067e2e0c31d828905561cdc05d81ab16ea10ec1f182f3014202e42b18577082e138a0b3c71f0aa60ec42b1415591d623b419f8b7f143a22d401a8a9d1372154c31d8289055602ec0d583b70ac500be5c7843d137e270c01741438aa604861d88562823b3df47c78ed315122e5476d83cb1d8e3cd453c885d15b62b52077cf7d1b52233c0a08dbb1b8a347c1b0832d156a380c6fa8dfd1c2e143c4738ed316fe1a0c00586291706287430d89dd13b22a9448e829f0bee168c2a186e302fe186469b8e330ffa128c58886030df2269476380ef097e17bc55c8f0f15d103be7698b871d8e3b6c30e8b4881cf3f7c7be845f1b52233c0a08dbb1b8a2ad47018df51bfa385c28788e71da6002c314899f13563cb478480e7170623ac476863b051226ac784899f1e5a19047ef8f7d1bea239c7698a1d14d22a940df85a30a6e212c0bf85431c66186420f8b11094638244d286f90cb63b7c25f8a7911263b1c55b8edb0e122d244b38f0f0b222e52073cf1b1c120ab452c83b302fe38cc58889a51dbe1bd444980d3897e2adc5cf40bb89de134a05cc57703ed02de144876d0e461672044cb85034e05e45e68296807719dc57640358aaa251a016c02d00762e2c01a8088814715dc59f4089899a132401f84ef028500be39a86a0805b00ec5c5803f01a6022427787b706be221c21384330b0a11040178a39148202dc23884730996245c051850b161a16941f180a1005a039c08e40a3811200bc05b8c11171e1ae42c684591efa3e3c2658da90076034c5c588870b0a290469b8107079228e427783731da223447848035166e3cf401f8fb11d7a233c0a0800b170636ec5798499065a2ad47018fdf0c52028c1528289148e18f40c6824d0242247470b850f0a861bcc52b8e33083e264407d8b111c122942051c6db0b4900be01d8b8b006a2e1c05184cb005e11cc1f18aff0a71028e27784d30b5a06ac1f18748812f1a6434b88fd0eda22ac46b4035807613bc01f8035099a1cf421886da806b36a404b8d2106c20f244678141001637d4700862900760ac401f80d301123ec42778ebd11a2221c7848f3d0b0a028c01d84ef06be025c158803f017211c423984cb122e01fc01a40b989de134c2d681ab06d9028e5c38ed11472290469b8377110a1b6c3898ab50c3237fc70b850f0de61ff44c88edf0dea12fc0518b8f1f1e163405b847108e6116426585a5122e3df4365807f161a21f402c8ad316263f7a05bc4ef09a616b40d583e30f45028e2778c1109a616b40d583e305d60a1a04bc03b007e13bc04b84cd0e7a1b6c21840979442034c341803b056200fc0448fb109de112c3db835f0c1222640318b8f0b1a03bc26586cb00fe028c277835f007e132c158807f08e6182452f83d70b4a0f8c04b40a3970e3b4455f8a411a6e1b6c08385a5161a197c02c8ad30bc626bc45e81a480c713bc60884d30b5a06ac1f5403b97162dfc069808909de1a0c5108167182213242658b8f00c6191442b848901222abc21680a300762dfc3418a21157d00ee2bb80430d96108c01d823f1706))) (q (ReplayFast.packedGroup 6 0x2e0c28680570949049e137812680d315dc43c405f80d2017c20043e79712241c1f345ab82ee0942227cb7f0c8a288422745a986c217946e28b5516e5168e2ed8ad70f190d2e3ef834a8b23154c29d45138a262e2a270c19d09fe138426a42ed9c120bb208bc09f022d162669b8885119916065c489850ee915e60b586208ae31004220858e8ad72e1c4638a450b1d158e5c282a3113d15265bf808d05621ad22a3cdf51c1214dc590452583762c1226ec79309de137223dc47b17190e6e2b9831116d60cea1ccc39b0731146e2d983da80fb01f4143451392ee1a9a03ec91700f9143e060865e89f72e344598a64871b12fc38342638ad6098c12a4273871a0e4c13943998b320e644f644f993620a1a27ac3330a1a0f32275c4f51715131e784835c84ef190c40d427384ee09ca261cb8b12ee28f41d144af92ee2cac4ed8a9c894b0b3c323449590d21ee223dcb3708f512265c687550c4e29f4252447b971a2b5c4e5405d8b32017414e4425859e10920f2c97703c90186030829c86bb3bcc55b8ed31efa0bac76d8f0f1e4a1c344b3835c88d3067450f437787da2c0213dc1b706ed09de13d8277053905d6167817488c721845aa4077971e15cc03b44619f620f42221c7910b2610e632085aa88471a6434b811c882f2cdc17f440d971a1c9c559865680bb021c02e44058ade2e6a0f1c1e315010fce5c7857311150f6e2bb847a87b30fbc1f8838087ab15bc21c43cd833a28ca1d2c9470c6e05bc0a882250e9d05d62ba817504a10e8e50e855d0cb90e266fe893f16210b6627782d8856f13ac15b42dd87922d5416e8ab482bb153c0ae83858aee289a1becb0d050d0dee21d8b0686ef06c4143437388b2136a12bcb370e4625d4322885702ee102412b436d9c4e1ff21b5c5e106510d9e5bf867f175d0c2e5bf8a2b06150d965bf8d2106ed0d8e7be8f1b1e461c341d2435d971e2e342c68f7d1f1e1b745ca8f1b0796186c79a435b98a629321a8c5071d790d2645a891e868f11643f9434588b2262219ac0c310dd0c2e55180fe85e70cd45b142c7858e1f02175cb871da618745af42cb887a1f3c18242c7915e0f4a156c33f11390a9e5c282a10a3d0a465c18601142e25e4364426790f63482122c7151e1e1c3c792890e841f2e2c5108a4b157d072e0008b8d08b2139c0e541ed975a2e120c6ca21007505563e8861e82533f7c1b4854f172903d65c388c7148a228a024ce09068900b63c984d2800300045c540238f2e20d425940018002008c01684c90db6066c2d2402d804600b4000850d170e022407a86a7140611045208577059e0294583804f00920f8c599402b959e2ab42cb402396fe00b4000850d170e239c0ce8a1d0076292c4f7865d088202942bb819d059e04a423984c312662b0c0ee81ed0d960464011802b07c62cca094c0a502aa03d431b8027804e18e207ac15702a103be1ea853e805f2e0c4398b78800304a407a8fb1005e00b450e8da91e7a03bc5c388e7041e0a442c28f1b088229042bb8d37110a295c7198001076202e41ea84c68003233c0a0800b1b763714083832d156a380c3148fdf17062e3c5c38af3093200042838ed1166e1634784875f0eea1f9c690837b0f2e0a244db8e09104e294420f8b110766269437c8edf097e3bcc55b8f230e1a063441685af08fe3e3c7be86dd12ce3b6c5ca8ec7079629e479a88290b0d06365c3845514ce0a7a077c02d005e03d40948b8f141a2ff450e88b50c0a1fbc40c80ef08e211cc265818c81df03bc2b287f309e22822094c129005e03d46dd802d143a36a479e8245005e2ff4133847108e6132c0c6426781de13bc2b24245970e3b4447382910b0a290469b8107065a36a44678dbb1b8a2ad436d857705623ec47ef8a0d08fe3c247be84ef04ce00fc27785071b52233c0a08df51c0237f470b850f001618a452b8e33083e0ecc37c84bf0db60a441588b8f0b1a3e3c23884730992132c2d2891700fe1b2c43e80591c122b4c52c82451625099e07780a109a50916588822b934a3b7a094ca0d0251083e3538266825303d4017802d089602243538b8717fa04a426580ee82531b6c43f85a5168600d45658a9d02ee2dd207ac02d005e140c5c38291041e15d46088a03088203d41d880b907aa14fa07ac02d0a062e1c0178a1d04561fbc3af8c1109f6140459b820f011e03d208fc3e30db20c3a07ac2911406029422088b5056202ec36d811f061e057c12f80c10066091409480f485232e1452b420f841e00b2133cb85034e0a9c14880c513f508ae0168503170e304401788b50562083c01a88f70b4e047e01a8143153a022405d85751406110452080a50db60c2c18784130356030408f802502cd083e2818b870d4e02220fbc2b90a9107a623985a503cf0f8c48c40f186920d1c07841e593ba1fda0f1c2a90b4906fe24c8288835312bc5ce8acf0cad06963cb881e831b21fc36d82868253152c094416789de134a08ec76d0ec20a22031c641172500be5bf802d005e1d7c1d8879e805f02245bf802d005e3f7c5a98b57143a16142208f3d0d0636a44678141001636ec6e28d1f06c20cb455a8e030c523ec45c188b5089637d46fe8e170a1e018c5c78f8f0b1a15dc29b847f141a3df4784811d0a0e00ec4f780011a6e3c6c05286fd0c321ff41d9816708be11c423984cb0986) (q (ReplayFast.packedGroup 6 0x9c4354833516ae373c6e886250f9a21f4246856d12ba25ba418cb551b8a36ec0ce86091062066c22f885316ae2e4429084590b4a2e3c5c682cf0106027c4b88b890b4214b44eb83050b562b04573869e90fb2e445218a0d0b422e3219acb85058a0cd243cc2dd06c2347c467885b170a030c147886f970636ec31887a69073209c20f482b96fe1a0c3cd470f97222c3436d85a50e1d20a64bb89931712154c2db4823965e2e0a40fc441148223ca37bc6f713e91a860bb857f0d4120662aa894690272b6432d46f7972211c423980d088db005c0088b9108da0faa37acb87118e2bbc47a44538a9e114c29d45d98dea1bdc54c8ede861b10ec052830d0bb120461b0832c85df0bbc46847f9948a1b7a3fbc4ef0d4d03ae07580d68feb13bc26b47d3971203fc3af47c781fe0002104c2090f711e563ca8b108f830b944618b6b170d01ae10b8dbb00d51eae5758b868f4f37145aa41d9841207622cbc0ff140511de7cf858d08ee2e32248c45f08ca1242294cb890a520c942cb45e98f6a2a7a2b4c569021a16aa07bcb7f0bd203da3cdcae316fd12b65bf85b109591e4622f83f68f1b27245c64785889628d23bbc44b0a0615a45c34775970a21cc2974769971225dc294476194422afa3a7ce151c551cee6e78dd10f9a1f4c5ce44958eb212521f3cb890762154c1f3473185de1eda38fca210d77191435d4507867e0ccc45140d39efa2e1c76885071dbe1be4069471d8a1a0ccc1e6471b8a1a0ccc1e640cb8196033c06685a517210a362bb89f0851712ec5c840cb97220fdc1d88b8b17120ed4065833f141d032e5c5828d05160a140658a2113cd12e65c584b90a662e244c38a028e1f2e442a886368adf15bc5bf80c28adf2e442b7828d0e1e15dc25c470f971227d45078b87067e083a0a7c14f0cd91bf65c18735005d1bee5c885750971157e2af84f68dcf05bc3bb45f3851215742f9468b8f561e9c34f456f819e03342d28b9087cb2e24046855307c90b7e395878c82c725d424c82de81a73bcc06940b382c602ca2b4c97f1705076e22584d8807b00f40ed44ed889613420ebc46503ad10165408a390b1d07fe0fc81ff103507de2b78569080a13b40fb455182de24ca205ca3d0d16194c2a844078762102c20346b590e60b2419144bb8ae612ea0d2c28902ca058c0d28a5d17191a660d58339030913965778af486e713941b945f5970617d43df8420809b01345c341d789de075a309c4f10ac917ce494842c83af0ccc447408b8116075a2f6c4ff0a162e6a054c0a90a451676277803f015d165e33c83d3011e03ca243c5f3020111e62c7895302020e542f644359a42039468f4349862210ec203426d9456176c56b8348839b10c42f041a982ee1cdc4998b8280bf15dc05282cf0156046402f829c81cf24440738b9108b22032073c95712aa256c5bf827d1716239c3418a2b171a22d45a980e70b3a06a413685971656121c23c85d1086a1154578871d039a03fc2c2892b124e24b425587e9125d11e65c688b512ae2dfc13e8b8b0d06256c5a980e70b3a165c2aa826d11ce06a45c88a2b08f2184c4cd8455128e16140e684650d3110d65bf86410df610d234cc92b0d6916765c6895716fe09f45c5868312b62d4c073859d1716239c5158b910b6616144968b8d07620eec1de845f116a00d429a88e50e3e20e431d84550eda07e41528757125d167622f87a284fb2d5c5c5426d90a6217c4ab8b8d116a2b0434c8486835322d4136859d0b8a2cc4073827d17162d5c0d446e385420a6a361c57f08fd060e359861303051ad649384aa8d4f141423284d88d332cac2cb469797061804577840e880b15a42024685971e0c4438d467f974a2e4233bc9a905fa0d5203fc03700fd17ee14485fb0f65120e2418b8686570cac6e78141119e36a45f58dd0833f2e0c0cf8768864f010c19342578fba095a252c4a5171106a60d48b8c825304a45c842c7971228ac163415d82ba2e4205bc0b71719025e4bb809681432fec05045a9919216a21d0c8c907410e8e1d18b8a870b0e145c84603924223fa217c85b0c0505ae0b58b82885b296c21643db87b62e421d7c3af17090b6619982d883ef10bc0fb403b80762e2a11fc23f172100ae0158b8c80c7018c5c44673953a2e2225ccb91097214ca041c3b90105024e05f8092895f12bc5c4433d867a26c232bc97d0e61043e070810e85bb0b744d646558042007410b4647807e1cf2302c605171101ee5bf812500f622da31cc755053e22fc24844d189a22f9426d462789ca136a1f2c3e5171118865bf885b0d35187e5958b311739110e2218b7e8c330cfc272845c8c130cfc54542bd93c228dc15e4603856a22820e3c1c7174117b6021835687cb0bbc1f242df82ee0b7a2f4c12d0dbd179e0d88473065d1786272845908b9020e04186d8849f10ec08c4247848e093c33445df97160cfc199803b170d176600b801107c615dc1fd45d7872a25a45c345af834e1d9c5c2456d93ca27ac5ce442d9152235a1ffc2e5118e0ffa1d4c599053a15b403888d482db2e3c57786a0805305b401443a18b522c421afc35f085909d612f826104ea0e841d4829c89f31b6c0fe423b856208ea0fec33b09f105ae100816b03f9024e049881288d31434234451b90da21d418244a5860a29fa1bec6db06f9100628d8b9084df) (ReplayFast.packedGroup 6 0xa4622d87f285070a4c1f9409196fe1a0c0484281971a1c8c3b9427f8106169213cc0cd173108666a68d4b12a21bfc3974167850209fc13c82830dca19ba094cf2b13e63cb2085cfb117223f7c2268b9508b204a207dc3331015034e5c884650df501ae23286fa808f3b4c5c3861d0df100ae15a82d710ae2e442bb80a50056068c0d586370b4a0f8c26584cf0b6e21442a5804708ca2e3c0ce8b830b5e21cc2bb80a501a62bbc2b4404780d62e1c21d8577014a0434085804704aa0f5408d83810b4e0c241cc85be80d707a4114806b04a9034e2bb80a5033a06ac5c181e910e6180457785af045217a2035cb8702220b0416983910235019e10c841480c716642f4403b8a9e0f6a015c2911a3e0d842f28141001601f47018629104e382416b885714b20ad416e8e3310b601ac0b3832d06ba2e442bb8b8b05ae01ac0b38f8f171e0a4468f83610bca0504005807d1c0618a44138e0910ae29643fe83b3056a0b747198b11134a17645c8847f171a3df42c6802b17220ec424d402b9e1200ac25f803b129625dc034836f06f213bc26a403b971628847d88f3d1862216c7ef82b5007613ac49c89371d7a20cc417883509de1c6c76286c9142e1a5c77089a71502102c589402b9da20b5c5c8885700d60cd422f8167171e11fc5c6858d1efa2e2c5108fb11f1e3cf403e82911a3e0d842f281411c06209c7048a590ffa0ad416e8e331622269400586290766217c4298c311fbe3c2401582911a3e0d842f28141001601f47018629104e382416b885714b21ff41d982b505ba38cc58889a50bb23c2425f806b02ce2e3c23f8b8d0b1a3df45c58a211f623e3c79e8b9110b63f7c19f88e71d7a03ec2778ec51052186c26a85ef1db620bc41a81cb156e0bf4384806312ce2e541e58f351e4a3c3c5a48ee71dd21cbc4b080670c0500ae3b0865d16ae3c6c07d894b01a622d44cb802b09510d765068b88865b0ed43fe83b3162226942ec8ed31dbe224c1058f3d06c63ec45c38b911b523f7c277871b0aca2e0c6dd8459065a28344498f09156e2e3445a8f7d170e18745c58a21171e3cf41ae8ec70a8e150c32a882d109605a43848967172a0f2c79a8f231e3623a44bb806307350ed65068b88873723ec4b543639f62224c1058b8717223f7c75e84ef0c3a3b142b28459141a131a19acb8b14420efc01d833f09de134a0b3cb8b17221134232894b0df62e245108585067e059a035cf3d171601f41488d1f06c217940a08e03104e382416b885714b21ff415a82dd1c662c444d2800b0c520ecc42d8da9148228f45c88a431efa17647698edf1126082c5068f09156e3c6c791870d12ce2e1c7ef8fb1066a0d8c5ca84b70796151c79a885d15b61c6c035433581760e6c40542dd858a069c14d8b8b01961bdc44142d7856a2e140d3851e80b715d402d429189de295c7198e0900fa2e1442b8a591622216c6d488cf0282380c413841f134a14dc6fa86150dde0ecc16e8b910d5a0ad41488a57170a0b74387885b17221aac34e86a50d5a1aa45c1887304e2194c41a83350d2e2e3c2ba84650b2214ec2aa82d6866b2e2c5408b0b131a2302148cf1b0db628345c4829117221b6c2a88933033a00fc586843103a616940ee84d685230a445c1860110e62e2c52086ad1722155c0ec8835089a13942cb840f171d0a4675e8b8310e62e445068f0917123cf45c58fb110be216c7ef8b57106a290c5c68f7d066a252c1dd85df0f26134c26a8465089600045c78f8f052211dc2ad4335970621cc7ef844d09ca2e3c7c7829116f50b7652b8b85170e2e4419e82dd128e1b6c2d242dd867a216c5c886ad0d5215542a982d70a4e25c42d242d797220efc11c85df09a108e65c48239039500261698008853310ac1f2407d80fa36a442d829910de17941b085631a3d0a6603e842f1b5100e601c80fc84e318043fc423985fa167a0ecc8ed13a1069609289f880fb01f45c8418b922e03f203ec27105ba233c43c82e7031636ec6e28b55034a062c14c81d917162e1c1b08d1f0d5a0cfc01d83b505ae25bc5fd83390db60cd403e41d997162e1c52086011ba2373c10c865506c2347c34e86a50d5a1aa415a803f09de08e447388ef03b20abc3118427085615dc0528a5717122e1443986df0db619340c8879315021e5c0598697171a2e3c2d08a230a023044271840083b32e2c520891d09de0d8468f803f0c021a7435282b503b221cc36f86db0f26134c05984d50e7a117c23285a5171a112c48b869916c21d0c088857f0b9508e614c8b8b170e29041b08d1f0d5a00ec1da82d703b22e1c30083611a3e21cc41a82390db6112c246c79309a90cd63c9864685af37446e78219055e085c2bb80a5015614e421f843709c50a661dd84710f4508ce5778b8e834b0ccc18681a483b30d8468f8b8501860b5a0d2c1a506c2347c23984f8834b0d8468f85ad09f1062e0c5847107761e8a0c5c3611a3e0a6436d819d17161ab438d8b870316067427783611a3e0cfc0cd8334831700ec2468b8715de21cc30086a50d3a2e2c52086df0d561ab415a803b1146062c119883510661ecc08082ab0e6e0a1c3dc81a500660762246c3b5171e15cc23282d0866b191c1434271971609c45c88577105109c65c58a3d05ba0d8468f869d0d5a1aa4467865d067e09c443c82e710620d8468f86ad1716))))) (q (q (q (ReplayFast.packedGroup 6 0x2c4201406d8a260efc2758a03088201b412d833f172220345c683bf0d7230d40a189470aaa1dc404787a307760ef4052857714062e0c19c8637055612743ac8ad70b8e0a240e2863b16fe03c429282b50442084c4d9449d971a1e4c34b425b867211045c88b8f0f460ef424e406d97221e8c1dd83bd014a15dc4a380270eae0b3c31b806d044b089412d469786860004197466f886200b232dc019158d00ee01d8b908ab7036c070855a8cab11642328b1d1719194e70485370dd518fe096871e8c4f18744a743898a6e0e22305ce110c0714dc44b45fb8882280a2f8c61b1e363c7a148c08d1009003e009800f03460a42109c2c904a9019e6e78dd10426019c10b433b970e140c19d44d79d8a135a2f7c8570d75100e1fe8c05080515361d8854c83ab3b1c30540738b6614ca038c07300e207522d7c45b165a25444b741b9837216bc5c1456d8ada2e122f5c19d09de1d4a2f2ca150c3a2e1a2ecc36110de36a21a4c0a50691151e6dd85468a4f253c29385cb95323b6a191c051064511465c784510a060ccc31345c987020a2a2e1cb8901fe16822dac3b1070216821b0c36116aa2ad44ea88108b5315fc2ba86ae8b4f21845aa4597859e21c22c8c5050bcd15b642d852e8ad315cc1888b6a8597276c3e282ca86c70ec41b1402f97061d94017453d81b22e1c540853c8acb0bf43c6455b8cf6216c2f545578dee0a6a266c3b706c50cee188843b0675127e25b882686772e1c19d85b5050d09a61608269013209521b1c57506c5127605280bb061d125e5c8849708be11b4145832f077a1e4a004c43f001106ce5c8846d05160cbc1de827a832b06540d986e8892f125c2ab84410a062e1c24f849d1722117c5c58a39168211b401644a184ca198a24bc49d08be2e4419c853b0942133424b83e30cca089446a45578a062e1c2828b830942127454b845f0aae0cfc26687af0bfe1db415484310a76199411288d48aaf141422f8b830a062a4424e8a97171623d43b682a917220b441dd802d89de00b20a7c33f06662e1c51c814e891b382429b831b9c220db20f6c45913060efc2ef41d9884e2e4475e81ed17160ccc2ab8b831b76202c5c7831b1b52233c6e285650a8e2ad469b8811067a34840ec848d0ab60b9c5c64565863636a44678a571c66150a2adc4990fa512365c880830b4a16b43f8431b8aae36ec0058a571c6612342ab8b831716295c3ac8855172207b41998dbb10162e3c2138ebd10de151c2298d371a4207641cd88730bea0cf43ef87dd148e156c2ed8855144a159409c831a8acb07643958ad70eda1f4c454875501062a0c2d288188ab72e341a38459034618da246c4bb0919041e0838b55156a27545d5455783da0ccc28683cc8a8f111c6e28ab510de36a45d5435b971222d459b835b0ebd121e30a848683db07b45c54543894612dc246c629104e12320b1ca5d02c506b622381ac8a4f3bd455b45119dea2ae2105cef5041514067798ab889f326942ec44f7934a3b82272c9910bb1135e4c88ee0898f38a4588432b8656380225dc32b1c05002e195800a8283050470044b78282380a251c1410015116e389865a87931c4c6ff436186c20f22229c3610bc9041e08383c8829b05345c744158b2e2e2a206c7e1170902f605e85fa809316a402443b5876a2e221cdc39b17090b5e0d182d6875f1d845c54399918a1f021c1c5050eed0c262298b9085cf290c5c84237819e0ce40de803082cf1c0c0b3422f972215dc1de85b683db2e1c52b84271d7a30d4473822f046e2e3c0f68141065617946de81070b8e0e6469b41ed83da295c7198414846f07b45c38a57084e3af411b8381186a38cc18485e50282105211bc4bb172108be0f68a571c6636a44678141082907b65c38a571722109c75e8b8b186a239c1738b8b186a2e1c52b8b91084e3af40f684271d7a2e44586819d0fee2e3c1178b0d010616945458551086108be5c4847b08b208da0f6cb8310de1d642f2810706c20c240f68d371a420e04502822f15e90b9e4d682e7020e0d841848d371a420e0450581d9089a2e3c3d58a47075e26142bb849b171108de0cb8636845f17c45c58a410fba291c2cb823717120e0c1174399970e290442a839b0f56291a18dc13b08b50c2608383611a6e3484512830885bf1d6443482de845f2e3456b872b0636176c42b822f0732103422d8454873323ac1cc445b8c7e2aa2216c8eb131a10b220ac41508b5121e314848688b7128c22d841e891b107c25144879072128a22dce03104d109e213832b1b761c3a213c42714ad111e08385e4884f38cc21383708867382429b874e884f382400585370ddd10560058e030c51103e20980fc88032e0c3b184008817095c5c64401970621cc34b43f389de1232124cb8315de25ca0a6cb83081e1cdc35e814d049108ee5c18aef124618bc14f415f811a154c469403984760ac40af829d082600e21f2cb8b088e11242c243db8d062e2a1d7cb850f2e0eba1eac33f0cb90ed659b85c287371a443ba406b80d62e421ccca250bb6247a175cc3505d1053e0a7858e841b0bac3f68b4883f307e410685c48703252c5c843638aa6119429f435d96922af454c86ec857310cc15c84f685330a645c4433591621a8c4fb841117110cb60ce86a686132e2c520851085bb172424342d788e62b2a149c2b10b4d) (q (ReplayFast.packedGroup 6 0x67c0988b8f05ce0d9c289827d1716191442b8b8d16a62e8c101830b082a1f4c5b78441031d080e5c68a5d0501080640d8a0d032a1d520cfc71d170d05165c6814506521d541ce86890ed61c8c0cf41cd97222e241d8879e838f0d7478741bf9b8a169a0b1c08303f905467048162825f055c0a841058bfe06fa036c06d172102be2208a41109901b65c58201040a2e1c0978a41128624ec51f84410d0628840988645171e001c42b80590146165c16780af109a04fc0b28b8d0e9a291c0e382e90f42080c5a9810500d9071e2bb80d1077611c4299416588b207341de8748825f0804102812f037205145c38b8b0d0628840988645171e215c02c8577040e2e3459b874d148e087419f8a11038e04141548307014e080c4cc86bf0c9217bc02187b502ca10241d8872915f505965c687b50a6610242d281650e5613bc46f865e84072cdc3d0814506520e743b5819f0e56102401341c7926a05145c7874d148e2cdc2bb8683144204c432288571502071c3b681c116c2080c40d421d97162884322868310ae046432e89850eba14e411a84ef0d5608c43a0412f970e2e3c096cb8b0d062884322885700b2081c5c6874d025e291c49982a5027e17f45ee816f0e3e1e6c31b812d08e20daa097cb8b0d0628841038b8d0aee19140038857033a0bac06582c305360a8c3cd813f043a1a0c3228857000e0bac0ce82c305360a8c3cd8043027e15dc02c833f0cbe04bc154871107c6028a097c12f1501087608c865d0f22095c07f420788b2186408c874880db1a0c5c788570eda1d740e3806d0956164c38f42058a1a0ccc1e64203904a1ed40524201971228320fdcb0d04fd07de161856f0535001e41d800683db2d2428841c98456189a02fcec500bd065e33f8b8c82c72ce4305414996722e02075c3cb021502de6fe831a813714341e6406d827e1a72003c0071715017e27b8526809b11941a64027814a15dc3da40078d061ea4164885700b209dc510805f000e0cfc47688e711d62e1c0ce86a5171e2e442348b8d166e22d402686c50d9a17bc1838901016d001e02f868304ee288432287a90592016441f8b91033a001c36286d10d9a17bc08c8307027e15dc23a8b8f01d62e340138b8d0eda095c07f40278f3e1fba003c19d1722017c13b8a210c8a1a0c00383810d5204643f78b8d08b2051c01381970c6d001e5c8805f04ee288432280070882282c04d8277033a2e4402f8147068e2e1c5c8845900d9026e5c6868716de26f405c404d970e10ec04d804c81d72e443418a210232116401d40079722017c341827714420b2402c814917220674273845909b213fc28587a916ae1a0c13b8a2102620b2442b8059000e2e4422c82a50749001e19480070c0e10dc44080ea800f1a0c51081310652181c4408b9108b22d5c36a8369000e15020a4cb8d01ae197459b8b570d06288409886450f52215c19480ff0c0e1c8c440881b043a1b5206bc19d054a17441b384ef015e1a9c06b8b8f01c602fc23d85a50142134a0a3c45910d503ae36a8515043e113a02fc27714421a0c164805f070203ac36886cd094e046419f883f0e362a2c5c88b8708be14b422c840b150103ae3d4805f07021a0c13b8a210262191442b819d17220ec41de87f7171e0b9c5c68b370b6a028c1f18431161a0f3424e80ea82330e0432e40eb889e20ac11c81af0232122202fc0590f5209dc02f80eb0da21a0c51086c50c921b3418385ef027e051c07680e50e722e4430486d70b49051e51086830592226441f80ff172215dc0ce847503da2e3c5c6812f8eda095a075c85704ee191402c82c900be03ac415813f0d06288409887a90652181c440844f043e2d5c36a4119827e1e2c12d40af94421a0c42b863f0121017e13b8a210592067441f871b17222e1c3fb8b8f00be1b342fe83070aee07b45c6874d0eda095c144405f833a2e443fb8b8f16a62d5c277885704ee19143558683144204c43d482c900b2017c19f81470c1202bc1aa85e10652117c238847305fa183408c82d50d960c9c100809108260daa02fc19d17221fdc5c787a91b7a2104719871b170e3f7c41f8b5316ae215c13b86450d56288434182c900b20ebc0fb8149040a080402f8203040e2e44277819d0d561ea4164805908b2092c26c850b02c604bc39f82f703f5058e2a08b9b059a0ae40e4882b0d361ab202fcb8d00be0cdc3418b911442215c02c84410cba1d24264847302c603fc09f80910e3e245c53841f78e362e1c1d78f1b1e7a06743fb8f8f171e3af400588611a6e111c6e28b5509763b447d884ef0c8a215c1ab8355151613842f087db05fa117c23b8b8d1efa2cdc41b81191b521b2c5d582050402080c3118b3915ba22942f182af15fa0b8c784874500be2e1c22084370cda22f414f88e303ee1a6a1b5c91701ad04c60a5813083f70e7c4324149833a1ea4164805906d607ea098c1490bdd04665c68b370e5618cc3c685930f1617ba04dc09b11e604c408c46af8a0a288a356c13f04b504c6098844e8d5700fc021882a84ef2e2413b83b117211aa61d88b90804f110436880a5004d11a622c84688d4b0b2423a469d8292096a075c0e501d5127622f8a8a880710c4545436b89921d2213bc79f171104be04d812f086e046212dc36b064d071652e851c82871bdc71940f1971220f413b4095812a) (ReplayFast.packedGroup 6 0x209a107c85d0e5d05761158ec504fa3b6c4b38b490e2a095c10740079722001c5c684590bc20ce40ae42199f620862122c8610f4d08de78f8207163d01b6430806c831f1c1c40b8967031d086610c80c8841f06b41e5820f019108661e88194841f24c40ca41e79f06079a0fdced1170e1be41a884e483d3243438b41e7921a3e620f1cf251e6d076e791870a83933c8c79b41c189461bba0d9c6150ddd06be25186288017002c31441ad9fbe11aa0cacfdf096105fe470824482d7117c32a416590aa0b7a0b1c00d03cd04be4eb82ca825b0a445c4411781b614f2082c55b16fd04061758b84801315ec00440d38392092a04bc361079101ee33d81ae80db06b45aa4057897e1c22026c405170d001e02b80ad1716001c036807b009a120c216849911fa2e4404b833d08e211cc2d281630552130c5c44057815a2e2c003806d00f60134241842d093223f45c8833d00ae025c23884730b4a058c48b82a91712045c4bb84410745025e0568b8b000e01b403d804d05b2120a03dc71b015a001c5c3851317122e3c069406d815a2e2c5c8800700da09bc19e82d908e2169448b816317122cdc4bb8771011e079a036c0ad000e2e1c2898a0d171101360368b90800f2e440038b8f009a001c5c78465036206dc31b406d80da04b2003c71b000e2e245c88b0d01460592003c4ef033a2e44003850508ca1362003cf8f015a186c00384ef033a21846d48b87118e2e2c51c8fdf1722163479e8c351f62096c03d8d3714ae2c3416781071c660404784812f015a2e2c5c88b87000e01ec0808f0914ae38cc6d48d37020e0b3c586819d04b63ec461a8f8f0c362cdc2778861118e28e47ef858d1e7a0aac24c81c11b7a02fc5d5809702a20ebc2c78d21020a076a097c12f075e163c690836503b60544082412f83c61822082c10508b23df2082ced11d7a3b1476d8da9119e128c1b084b70c520dc424f841f09ca06545a4802104ed040658681fb025e059203dcb8b170e1d34056800709de06744638657020201ec00380ad17162e4461a8977166e00fc5c38a3905562c340e080bf012e0ebc44c874682030ddc5408aab04fe1f6a04bc2ab171625dc19f8a07079a08e404781e680f702b432b8b8b1722096c5c388c71472025c5c882ab00f5025e54087d903d101ee5868164800f2e44003850508ca06ca003cb8717161cac05688c714722e44003819d007e13bc08287dd0fbe2a043ec866b0b1e179c1e6832f15de0cdc2188459059e07ec48b816b17122cdc4bb874d012e083c4218899148e01ec08085c10f1615941a94105833a001c5c38b8b015a231c51c8b91020a2e1c3958b910c122c34167817e820b1f641e6832f067204120f4cb910bce07ec041843109a105fe477845f0b4a0aa4540875d0cb205dc2d2809f0102094429686d881232dfc5108090826308dc0f440cb9106032a056c131172206d410c847108e605fa054c0ad01510b8e5c3866918a20f7215cc2b91291086609881b517220fdc1dd86e702fd08360278698839b2d2410c820c800f001c0e642d5917a255418942cd84f6013215cc5b309d504c65c8813101462e4458683e3172204143d142819a42162213fc4ef15fe191c117843084b701b40e64165810610ac2188731050d04c60988b8a829f1cd424a4131972204c45c78465009a16440db83ea82632e4438d8b8716fe215c0a7825b0eb615dc0b28b8d0e5612645068b89166e1d341448a470261096e5bf814f033a28345c48a210122010c277893303be1b2a101c25b170d053e38d8b8716fe215c0a782e7171a1cac5068b891442191459b874d0ab6291c2048026835f0a243ae891a82cb05942a8414f9a3e114c2518dbd1b8a118c25b86290e363b445bf868310ae38cc78d8da910c206744088b39152a107c1d981af1d7a13bc2728a0d17123c24510844f0c8a12fc34d8b5716a63f7c7d886a709d20b9c79e8151029d06be0ce871b170e2dfc3418857144a239c5068b89089e1914048869b035e1164273814709b201b4489834308ae282c0e541af96fe2e243228a25171a080c1da81af0ea9080e5c68b7f17121d7c32282030615095e78d872504ae3c8a13ecf1b0e161c1c79184f31e12017a12bc5010b961442094c5bd0252095a13bced11db62d24100868084b71154531829e84af1f144bc42199a6e0862125ced1170e08ac0ee4245970e0ffc2b842198432185a10fcec71db6083210ece1f04ca3872010c021003e28c2103c123026a1792102c13b027a1792100c019003628c20a7ca4f00be3b147918edb0e1a053a0eec94f06a2017a0e6c12d1721070658685a50805067e32786350695065625f805f0e12259c122418f87963f7c3ff414f9efa3e3c36e89671dce3ba45ca83ad0ea105160ee8b64826318f43698409166904b65bf8b0d0aa204b436d85a4825b0f8c3d1409b8666026a082c5a508e602fc04081e681af231c0a7406d800e06740264007800e1a0c5c540079722067c03681cd145604c43228b8f10ae2e2c00385fd184610543ee82e7171a080c45a8b370e460802003c18f039a067c5c780590a2a110400388430259001e0c7806d17160734515819f11ce016428a84410cba26144c08857000e191416782e7171a295c5c78105166e22d423d813101ae0ba420a876d0382051450681951035063e03681cd1456))) (q (ReplayFast.packedGroup 6 0x25e04b8a9483e30b240f8821885ff22b419442bf8d060c1a0c6c85b057d058e0c68b8a8027004c0b142f9876607ea090c41f090e07ea082cb91171e048408241d78f26075a13cc3b904f10a5614a8b7e855b2e245bf8a2112ee1a0c34d88ba815f02bc5c4427797122cdc4c08ac4820b09dc5c88b8f0aea029423282f9172204140568b8316fe215c5c78465014a15d45c483db07f22e2c51083bf02ba0b444a3846d05fe2e341de822d055a23541f0841b02e614bc17484310002225217cc7e9005610ec19985030d0a136c1f584df128e0c6c02884e3071e0e2a10dcb8f08ca2e1c2b4830d04350ab65bf82ff171201140008793065d086e2818685067504165c787e9043501961f6867b00c901165bf8b890c8a167c0828044843713bc5c78b9108ca2dfc1a88b87171200ac3228857170615d417c83f9171608742898683144202443558a8d067e23c447782ad16a62d5c26d869b05fe08e43c3878b0f02276c523844b087a0d64206881b103a086c3f186b70a350d465c880fb171d026604c8261069b084c2f4407b950201ea190c21306410d2e277879311350cc633e8294865319dc33c42958b9e1faa036c06d04b5088e12a822305290c9e2ea84ac8647217425e431d9e3613cc40b416782ce2e7218dc50900110c664a7805f0042081458a81508143114c1b084b7012e2a5420f805f129e02841d04317812e3842189c15110c50c1e5c280c513c50c165c48305160619c2175c4f3147507de15082ea83330a840cc81f685d71bdc3c442bf8f761c9c3ac85a2854f0a842b7864a850b006414240d1970a03444044291854e2e22142c01f013a2f743cc427d85ce2e32138cb8501a20a3a127c331162d090678f8201163d08fe0678322843301643634133809604cc12741cd8f261fca0c7c4b3051106065c282c505c105762498b9080c736ec5c18d1f1b52204403140e99706161c094831c815f2b8414f402b80560222031cb2d111a09f2015c06316fe0a440158b91170e119427780bb043a0cfc44d81ab07d500ae5c18b87171e2bbc5c8806305d60a445bf802b0eb21d9c3b1876507da13bc5c58683144228e43a683d50f2e1eb426a863b154a072c057843d106a1a6a057c5c30aee154c1e285b680570bac5c7858d170e018c4638b8315de3e3c5c885371bea347c12d8dfd08a60504413848d05222dfc2bb83db047e0b9c7be8b8b144228e44bb86f5014a1d3479e85131d7a2d4c5ab802b171e2bbc5bf82c910da20bc2d58b750b42190431d82890eda1ccc34f83150fca2e9a015c02b0c5e248c21e88bb0b4200d4320863b01d100ae5bf8b871f6225dc5108f09118e2e0c5778e090c3602bc300802a81d315640b5402b942e00ac138840105c6013431d8170815f36ec68f8da91022114c0a0825b104e06bc1d981fb097e37f47088ed1170e2e0c69b827d0e02092c76287091db6259c38a81ad04323ea454283cb14763c3c5a481cd014300841028b1480c72e445c1806309de1d9c057828b0176028444d40af9e7a0bac5c7858d1f1e347c2298df50282096c41381af1bfa12341d981fb141a3c2425f82e71efa382470885371b762e0c03187591b5220447d88f1b05223b444248e33112e092c0ed82c712ce0f2c38a8a85035a3ea410c40a1877a10c2031c06301762e44232857305a20ef41dd84310059018e1758b8f0b1a3e3c78d8b9105222e1c6fa8d1f04b637f42298141104e06bc5c18e09091a14dc1738a0d0aee38441d981fb1efa3c2425f8fb117163cf4052818107020eec1de8b5316ae018c5ab8b53170e02945c885770a6e2e3c2c68aef1f1e3c6c768886d04262104130825f1c6628c444b824b02ba0c4c0c78ebd155a2b3c4ac81290d6d018e0508b8315de3cac7968adb02520fc41f7806306421cd42c540a1831e092c44b8e33037637d468f825b1bfa38247088537141a3c242298141104e123412588971c661c045c18b87171602945c8857715de0bac1488ed116fe0b1407489630b5628c44118567129e34dc02c85f9149e204c75e8d4d1a96280c07388e70dfe02bc49d826d050a05ac0508a0e83032e443d1847308e214e45c580a51e7a3ec45068f0905ce3df42bb82eb171e16347c78f1b0522347c1838b910f4611cc23885391706029468f84531bea050412d8827035e37f424683b303f6283478484bf05ce3df47048e110aee14dc1758291059221d443682130b5608842dc818106320c5c21f843709c60afc18988971c66069c1204307860e38cc1628255044208a4120898f03750c1e7d884531bea050412d8827035e37f424683b303f612fc7048e110a6e3b445c38dbb1706225c12581db031e259c1838f2a86272e3c2c68f8f1e36092c0c78b5309510c2e796858713fa1cd40b54063800617e403143079e5a042c4fe89f7079608ec6d48811058d08765c58683075d07767688b87083e293c0ee821d112d0bae5c682e685bf14dc1b642d982523742165c2a900590b1e6fa881703923cac796885d1e3e27f44b782c71e1d087e10f8f0e858f194c10f42ab97062bbc43b42498e6e0922153c43d058d0a465068b8884ff19d4439827084fb347c5bf827d165904862a98465024109c632886e104e109f6416845b0b5e04ec2fb4277970a069c153426f83d21c642c68f9082ab2e0c2fc815484b7114c2ec42578976) (q (ReplayFast.packedGroup 6 0x7047048f7d1e3614cc2db8b3b08e2152c11080710036009c2bb85b70442152c2998b3b126607ac0f781df001209d404584c5007a0b3c05285770f322ccc21b84e30152148c05a86ce8117006c49981ef079901c66de82450ff60db41d981fb00e238cc44b824b060e022c04884c5099e00f2048cf7d1e363cf44b3810b0796205c56485ed0799022e2bc8f1b15ba205c0484071836a04aa033c577167e02942f584ef033a019c1de83bb07c610c41f98037028a1b2a033c0a5059e098c01385770b6e2ccc59d854b044210fc21b808a809315dc450827104420eec238853e803703c468f8dbb071e096c41380a50aee14dc7048105171a16347be8b8b1e36114c00d8a0d1e12012430e833308760c3403380711c66150c20f80cd077a3cf4068845f08ca16947c7805101d603442328f8f019a0ef42d2845f1e7a16cc68f8dbb071e096c413801b17162e3402480711c66107c229854317060c34033875916fe216c3418a0d1e12288405285770a6e3824082858d1efa3c6c57780cf16a62d5c2ee809908860dac1a6825f07ae039c5c682fd116a13bc17940e78c662cdc6fa87fb112e13e41c689670e2a06b4064819506522a141e5881700be3af407388e704d903ae76980470236098412f83d7070e0fc4795838d12ce1c540d680c9032a0ca454283cb102e253c0698a4f112e3af407587fa82373b4c7198b830eb22dfc42d868306663c245108d1f04b604145c6858d1efa3c6c109829516a62d5c6fa84430ff6225c069830712ce1c540d680c9032a0ca454283cb102e3cac094836b063e0f62078cb89141903ae23d8df481a3006c5c58b8d00920c3406683bd066600b2067c94512721972066cd1f1b760e3c12d882700362e2c5c6804900e238cc20f84530a860c34033831b08760ccc5068f09170602942bb85371c123df478d8105051614cc2db806910a21e7448580ab08be152c17284fb019a0974116859904e637d402587fb112e13e4067800308be2dfc3418a211706041457780d1059221cc2d58133087205aa068cb7f17061d6c0828aef0eb2216c3418a2104762d4c5ab89fd0c82110c2e181a90955033e769811b01a613f4183841d102e0242066c75916fe216c3418333144202945c6810511aa09540bb82c116a62d5c1c884430956112c577811b03e21eec0c187790efe0752048c3971e7a03aa038cb83061a019c3ac8b7f10b62e2c341843b066628840528577020a0b1437b825500e20ef40dd829b0442251c23985a5049e08fc028859b10e61dbc002823b163101c60528577058a09541fb85b715ca08a40984067814a15dc5c282c504aa019c1de81bb0a3e03441108473128d019e2bb83f70b6e11cc1108a7a809328345bf8a21170602942bb8105170e00ac3a6875b0c8a2cdc433872b00ce1d6424c8a470662102412680f10091019e0528577170a0b1412a8223045a033c06685a5128d0126109823a80372dfc5c58a211a3e36ec1c7825b104e02942bb85371c1204145c6858d1efa3c6c2298da909de20445068f0901221874199843b061a07dc1708f8f1c66150c20f801b077a16cc79e802d0f260fcc2d2817b08e6072c0288037030a37d404a87fb0602225c18184f902fa01c404e88d504a2085c2cc810d0ca62db469b820b0092253c0ed8b1f12ce3c7c38a81e305d9006e68f8dbb071e096c4138b8d01220b84719841f08a6150c18d843b066628347848da9102206045bf8b8b057e28845c180a50aee3df478d85330b6e242c055854b00ce054427c8f3d00362e3404885770b6e14cc79e8d1f04b6114c1708e330a8636ec1c78827083e36a4408843b014a02ac18d854b1216019c0a884f900d20b94199861d141a3c240c08b7f17160afc2778b831efa3c6c082874d15de0de426a81b90422073c6fa86530416253c183896702160f2c185881680373b4c1158627060e259c08583cb102e0b1c00d88570c8a1a6c59441cf820a2bbc2778b7f10ae191435581ce812328340c08b7f17160afc2778a21170602942bb8105170e00ac3a68aef10ae02443228b370086073c4a38539045e11c423985b30f2610c411c84d4839f089c11a822d0462074446a8213039e06e40bb820905d217fc5234227858a069c150822704a90c8e1a88323053d084605280ab00062b942cc82c911aa17a40bb882080372e1c277801b00960e4c10884cb02350b8616281a707150a565bf8b8914420a5413b840c83ef0ccc281844d08ca11b41de84dc81970b0c170880303ee032a198cb7f1442260419880fe873b0f2c1a3ca850651054e0a9829c82f71e4c1998b7f0c8a0fcc1a38611047101c6038817a80170cac005438f848a12ea0dfc1bf09750e2e37b86e286d73cb42c38621133e267431941c19c1214dc0e0436983fe24ba1b3cb89166e2a942224365970e28e437a423f858a08fa0eacb8d020a2dfc51084430b89071e0ea81c686270c4c58f42198432286c0ed421f9da2087a104c2090acd0bb60d683cb05da03221aec43d0f9604ba1acc68507c50d4e2cc8275150d0c8e1918b8886a32c8c5c44323916627dc1e942ed950a0ca40ca42db878e0c8c427404980920bb476382da856710a4159855e848b114c122825a837f151c22381be86773eac23043299f521182105cec709ed06b67d881ac83b7082c0ed4307897e076a10cc20b0e11) (ReplayFast.packedGroup 6 0x5a404b8459068a051c0ac833f02ee251c24280010eb205f42ff8adf0f021b0204bc4ef0076295c5c280071a6e035c1de83bb0f2605a40858f8f1e7a22140ad858d02962cdc0a883811da22e1c0ec8ebd1b762e0c7198f7d16a62d5c0c08da90396025c17e826682d30cbc26a83390b49042e01d83bd07760d2c05d843081af052c0ad8b870e9a295c5c28007170612641b282890c7a2bcc01d8381033e1b4c154816d118e28e459b8aef09de054406b8b870e9a2e1424c8365051218f43698b3709de0e04232810b05fa271c33c40d781ae052c0ad8b870e9a295c5c28007170612641b282890c7a1b4c59b84ef02a200ec1c0845902160bf44e3867881af05a419f833901ae123c2d2869502160a7c17e873516ea19e20adc03b171e0ef41dd834b017610c208ac32b1c123af412b87fb0242077402b8817022905461d8803a829700ec1d88b88825311cc2d640ab863a02aa08ac96707961c5454281ad0229045e5c58a3912ee161201dcb8b007504561948195019102862728257083d00ee5c8803b067a1e8c2d280810db100ee5c880a108b200ea085cb870e9a2e1424c897706ca05b40e5828909b6136415483370f2502865c88577170e295c5c280070296056c0c080a10e9216dc2678afe8143295c5c280070296056c5c38b9102f606046d488cf1e7a15dc5c180a509de2e3424c8f7d15de28340ec8ebd1b7638cc0508a0b142203fc2ff88f502fe0b9445e88d907f62c543d38257083e13940858bab1a6e00bc08a85aa8143295c5c280070296056c5c38b9102f606042bb84ef007e2e343a68b8309322cdc5778a0d014234dc4398a4102521d9408b897b11c6190c4fe82fe82532e1c5c18601148213bc5ab8b5315de0a2431e899905fe091c094876709aa1b2c11c8ad3140e1cb414f85d70ccd04a65c18b8715de1804520824710e6285c2108187053e0b8c3e7858311c5028652b8b85000e052c0ad8b87172205ec0c08da91e7a2e0c78d803f16ae2d4c5c6858d1efa3b445068f0903b23af46dd8e330a8e2eac05087650bfe095c20f84e5149e0c641838967025205ec5c38a57170a001c75e81d9029628340ad803f110a2e4479e80a111e22e0c052857715de17fc0bf8765030236a45ab8b53171a2bcc2c68b371efa3b446dd8e33107620bc0c18f8f012e34843228a2105ba0da41914129884204a440b83cb03d206b4064819506522a142268f8e82173b4475e8a4f1e363c240a8831901560c1c1cb83cb021502866dd8b87172206046d48bab0a8e2e145c68b831efa3b4471984990e9a0a2436984ef166e18f417f81911e3616347848257083e13945278319060e259c0c18f8f0e2a06b4064819506522a141e58133041e205a04bc1bf1e363c2404b841f09ca293c050830712ce1c540d680c9032a0ca454283cb0156205c16c83a083072e442bb846505a106062bb8b83170a02945c6874d15e61264577875902fa23c42ff8adf0f0210843608177112105f63958b8510aa2cdc1448a47081a18f4204821282f7052c5c3815b171a1d3452b8b85000e2e0c5798499166e2e445778a0d12ee0d944638a3902da0a24154863d0da6067c0b4833f0672035c24785a50eaa1a5429985190d6105a62778b8d166e05a4192823909b611c41f9416d8e562e1442a8b870e9a2bcc24c8b3715de0d944638289148e103431e86d308120b24053841b04aa1a8412c4169970e231c277803f171a2cdc52b8b85000e2e0c57787b706ae0bfc17e8a01138610f439a8837092e05b20adcb8f089902ae4318f1b015500a605282c900522242028ca57170a001c5c1805101821ad20a5cb8914190516592861d163d02d65c1858712f22c3a055c0b5026a02aa099cf1b102e072442e8adb1e3e085c189413194521b6c0dd412b9722020c2d28525002e1fc208dc0510de103c65c187bf0e0903ae547846f02b622e2073c3bd0b2902ae78d8f091712205c0e4824116510186055806081a30654194833b0b1a3e4442740cd8f861af205acf0900be218c7848b89102e072411b8586815b144c76940a99a6e151c6dd8b830b120c5c44686608133287431e89b881232cdc50e88b503c9022e5c1812916d2161a033ca3b0be2078a027cb9117162e0c045833300122e244bb8b7f144219140d387850112013c03386830d35022e5c18b8b170e0414577800914722e244bb8b7f144219140d3808900ce1a0c34d83d5009f2dfc5c486450012069c5078147113a117c02740438012069c153804280f70a840d3855680e30c543aa85a90b55019e15a88570a3d013e1b38b8c809311644c14043970a0a840d3851e80132e4400482e6807b13bc0ce87da80372dfc42d86831442175425986b3029601ea004c00917122832004c01b09ea006c2bb8b3f004e01245068f0916fe2e2c5108d1f08a602b46fa814108661a0c499817704ca1fa47c785790a6e07047048105171a16347be8f1b170e1d34033842f00120ef41dd83e31e7a09ec218804f16a62d5c221803d08be01c41528467108e010c28e818e80e338cc20f83b303f601c40f783cc80e336f412287fb112e092c18389670e2a06b4064819506522a141e5881702d21c9c33187d70faa12a201ec57700362cfc00483bd08622a2a004c01b0aee2cfc0138049141a3c2468f8453015a37d40a0843304ba029416782630a6e)))) (q (q (ReplayFast.packedGroup 6 0x2e12000cb9100022e341734001941a00045c2804f05422282000c009141a2e245bf864512ee28842d089dd166e09dc0148b87020a0004577836514720f544638857055a291c24c869b0e521cd455981ff081201940b586b1014e12d43da8320800300a45c38009147228345c4897716fe28841ea8b83004e2e0c0008b85036a0b0c14b40278bc22e32000c009141a2e245bf8977144200a45c38a3907aa2dfc5068b89001228844bb8b83082e00040048b7f141a2e2459b88570c8a0ab43948a2112ee01142048b83004d000600083cc80772dfc34180c5051d00a65c8833300522e340a381ab02520f8c5c68459032d00a65068b8b17122cdc0048b7f06b62e4438d804f170a215c5c180fb0c8a13bc1998105186a28844bb844f151a2d4c5ab82ad082e1a6c43d859304d6276c39a835f0f8a0e54453881d060a2b9c1b38a6b0d6d009609d813900122dfc2d88ba8802704dc193400f801218e4082400d9efa2e34768824b102e0f2c4318b1f1e3e12f40f3826f035a0344064400394ae2e140038b83001a1d643b380290026003c52b8b85000e2e0c006833d08760c343b187650ece02942bb803b171a014450e80ff116a2cdc01285810fde18143cb808f00c204743b682e5073220dc1fe8b4f0b1607f42d284190006054a030c43b171e0a0c0b980d680a3004c19e8b8901060ec42d2874880530ac405940258aee020c1d885a501de242a009ca57170a001c5c1800d0eb21d8c3b287670076004c22c84e7004a03fc0a384d90686072a012c0130aee15345c44013970e295c5c28007170600343b18765001e00ec5c6801301fe22d459b85fb004a1d343cb858101320ec420880b8804b295c5c2803b0026001c5c1800d0ec61d9407f8b8d0eb21d9c5c784650d2e12d2009cb89141900361738029141a00ec0128a1d001e003452b8b85000e2e0c5c68b37093201a461a801300a20e041de83bb170e1fbc339879303fa2004239806080d300ec012802914ae2e140038b83171a126459b8a0d143a003c0068101186a01445c3830d067a004c1c083bd0fde19cc2d28793101e01863098a08802700ec012802914ae2e14003800d001e28345c18b8d093230d40288b87067a0c342c0855d166e22d450e85770a6601a4485845f08e616941728889106e245c009810f011e0a241da85cd11b501465c685810aba2cdc45a8a1d014a15dc5c18aef0e9a0a2415285cd0bfe078402887e711120e040bf405184061d5422a829f087622f416a83350b1602e41bc836f077a16942684029971e057452b803b001a00945068b8f143a2e342e480290fdd012e0338f1f07962a1438c81ad0192065419482db067500962bb8b890762126a007ca57007628340128b8d00960cf4007404b970e2e142898b88804b012c01d8a0d171225dc45a8605137a27042c08a57170a001c5c1849908460092025c577141a2e2401d8977116a18144ef8b8f08ca012c19e83490a060d62025c03b141a2e2452b8b850a262e1a014c807102a0402012c977074500364428a57170a001c5c182c910e600340128a0d005200940288077171a003a014c577014a10ec028837b0052012c44882131f1e01d403083bd07c616940378a57170a001c5c18577042601841c08add10e60b241bd8f1b05ce3cf47848a571c662e140038dbb1a6e151c12b841f088e150c704803b171a3df42c6875f1a4202a43ca84f9071a259c38a81ad019206541948a850796205c0698ed306ea0dfc3fa400f88b2003c1f187488123034c54c894e80ef28345c4897700762874012800d14ae2e140038b8310ea21b461f8499085a2d4c257835b0b02024445a8b370fde23f42f9855d0ed2129404785cd13be2764097843d15ce2ab4567803f05761cd439486630a6a1b04093813f02ca0ccc1b9800f03960d3c17b82f101f20a72012c577004a2e3423f402594ae2e140038b83001a2e1c01d8499141a2e242c0874d05120a9405285770db6084c2d289b4801b295c5c28007007601dc10d809717122e3c2328b8310e60b24075800d0022042c1c085fb160e00941a5410b971e11942ba82d080530b2452b8b85000e2e0c052805b0aea21cc1f1830f017e00a2075c2c9171e029402d83ea81af029408f409786c62e3a03bc09700ee11445c64077971e025c2818465171e15d452b8b85000e2e0c43982c9007601dc21d80a500a20dec188868507c6012c2be8407171225dc59b8672812f295c5c28b8f00762e1c2898363171100ee5c8803b077a0eec04b8333025207f204bcb8b012e2e34173409794ae2e140038b870296056c5c1809710e61804052803b180a042c1de83bb0f2613bc1c081690396035c22c8485128d035e52b8b8502a23c2475e81d91c66001c6dd814b166e00ec1c084ef1706056c24c8b870e9a025c06b83bd07761e4c0b488730c020294602810b03960bf443d8d2104b6095c20f84e51e3636a44088ed1149e0c641838f3d14822bbc01f8f7d12ce055417e87930b1a3af419c850708620d047738133079607a40d680c9032a0ca45428f8f092e03aa0aac12909a6226c1f1845f054a20dc144850f1332044436585ab02aa0c52085cb8517062bcc3a684990eb205f421088f10f022b7a06bc36506ed025e01d8a57170a001c1de83bb0f2630145c38b83014a056c0a58af30e9a126457784ef0702) (q (ReplayFast.packedGroup 6 0x209c20f804f170e3c2478d8f3d00c204e42c3838d12ce0032028c75912462d1c4b9400d970e2e2c0018df51e7a024c02888a5001901863ac829f0476018405b40ef8ae6119400486db00d22e141688759077600b401e8aa1086100162b9846505a20eec1de8009000a03ac0348b8510e61d6401e400581b6125c232857317160b441d88b89006a251c18483bb077a0e0400482cd01de03ac27d80f30c022e2c5208b8901b61d345778c3516a62d5c43984eb0802001414480a50eb21e3c17d862d091617a431585170c9a16ac11082291352170c0868a2101ed03ce5c2806881df15cc23282d107760ef40eb8b8681d70244337408f811e3af2074c567041206740e940e7801201a436d40e189ea151a06dc2e71719011e02384e50a263af2033c06705d62e2206cc4591019018609e872700c1035e6d488cf1b762e0c12d87a70a8e183c69040d1970e1b6c04240cf95ba205a066c05f00ad03261838a1b00ad031e046842b01f9028e58685a5014618da061c5a50c6d02f63d183bb0db619ba05ac5a5003502ae58f8a0d1e11029e7c78b8f171a3df42c680bc813f2e0c30088730841026678d8ed1049602ac18380a680973af478d80991bea3b445c38dbb10de04540498f2b1e5a21741258863015627f418383970e5e012a04dc0e9026a02d204ccb8b00062e4204bcf0b171213cc02b40939c120e2203acb8902be0edc03a82868103020403440918562055c484408580020022041cb89144225dc2ef84d080972c7c0254065971e15cc23282d0807b2e3c1668465020a13bc158803f06961e4c218809900e5001e2d28006806f00fc1588b89002e0234215815f0315006e2bb89470f460f8c0d8816f044a1992003c015005900060448b7f171628844bb827d020a045c3418007170600ac57780cf124a283401d800100361d6401b40019716283401d827d000e00ac5bf80151e12144c75e80cd000237d40638d1f04b6209c3798b83020a288408b833f124a03ec29b8e090ff60db42728f8f15de36ec478861b1b52204401e80010a6e3cf46fa80c31096010c5968e33098e29e426b8091038e015c03383cb07861c5404b8329150a0b9c7be403d92d62a9403282cb0ed900de2ee896a800f2dfc5c58a21022e0cfc00384650a4216440db83ea800f144c75e80cd0002347c5bf8b8b1442026c00386f3006e38247c78117067e17847be8b5716a61a0c6fa8105118e186c54583cd093a00f40cc8e33083e139450680850ff60d841228da91b7a2d6442d81f501061a6434f85a90b4a16ac04f403780022dfc5c58a210136347c0038e091f1e045c19f85e11efa144c75e89771bea033430d856f1c660dc420f84e509de0f34285809316fe2e2c5108117067e00f413e8105093a2a2c06685131d7a15bc71983710002347c04d8007083e13947048f8f0bc23df44bb8b5716a623c4341874d147237d4463861b10b6020c34f85a9006e02143fd82451b7a019434587a50e6e19a42b68289031200ec0b88008812736a40e583610ff602142a982b307be0bd45f98353047900de277874b093600dc1e083c506a902167688537112e218c68f80071e7a2e2c0618f090076077402b89670e2a025c1948a850796019c58f8577050a1cba03ac093017e02142a980750071029e4b380a6817b1c5405e40a78e2a029a05ec347012d029e1ce809681070414221827c802f004400b8082812f03240d640738346025a020c131170900a60918028805f1a9c5c84027828a087a002cb8315de00bc0bb80db01c203643b288730d1a00142fe82a5171629044788027004a010405286db0aee094c2d585a50a7601cc114810d0442058c44c80f2800b02f40028b9101a1001606b80a70afe2e0c57785fd01c2036406d868d10e61d9401787b30dfa10840bb8a931536058414f800509de039c1998a2d1715039e073832517162904052847f0232094c29c879d1676166411084fb0b75039e2fe847914822e2a06bc0d901b62a045c540bd96fe00245c588f111d1029e5c580bd11e2029c5c880d1970a020403440bd97220b9c06d80e101b22e345c18aef005e05dc2fe876510e6078421082a5171623c405e8161053e1d5445e849105ae18da064c195019103360638d1f08a606ba063c0011bea347c2298140818704142c6827c817311cc373400788a6127c219825b0282001c6fa40b7814a084a059c139027a053a058c917081d01d603a83e88153068c16b86e70e7a05dc5c187591045020606380e68007000c0004079810201e2053cb7f11d2002204cc44b065d025e5c182d7042a05dc066405d8896134200cc019003a007c02e406d9a6e2214036408f8aaa154c3b881a10ce5020e5c483b7053101de0218a5680eb02c4096406f818e01a200ac011002a2e442d28011002e18da034c0430546030c146864b0a4a01bc0de84710c6d00ae000802a80cb117c2328233154901863aa8869053e1cd425040518aea27a201dc1230075004e09a8012808b14dc7048df5088e05042198044809f209c0904007800e0002022c107016d009e144868f1611001e52b80071709003e5c4800912ee2dfc510827d0076003c01388ba80772e24004897716fe288413e8029827204ec05740278afe1e7200dc10504fa1d345c187590492006a009c01316fd00065c58b7f141a0004341803b009e) (ReplayFast.packedGroup 6 0x96c0ce80b909de134c2388916808b2e3c2ba8465000a21cc5c58109021a03040ba865b00b6094412d80d7099a05dc69087590706020a012cb850ac6347c065825a802700144398b8b000637d401d80930c0228f406d8b7f1a3e0414012807d04b60d8457788c7004e06742778da90a0e15ac35780b30212043424e8a07002601c201dce350ade38ca019c00517120f9c2a983f50b6d008e011800d170d008e5c381431a3e008a013c71b04b5008e5c580031bea010404940078112001c5068b88801f00541a54007941a2e2c50e800512ee036c257800f004e01445bf810500762d4c5ab842d0046001c002851300662e1a003c051020a01a46e78b8b000637d40028513170e1c6c6dd832b104e036c5a9800b001e12bc7848a3d0f7a34dc0308da9008a0ecc023800705ce0082011c585120623ec4768905004601bc3e289d70b4218ec031876d03f101be1ae896b0f9e1f2c0b34051800a144c0284069800a2e2c5ab800f01b612bc50e89770f921f443e68625087a19cc2d08b3108920f9447d896b03262162013cb8b0d062dfc002851300122e1a007cb8b000637d40078da9119e05040028513170e009c51e8d3701c2209c6e88f090e3636ec5d5814905be01a4003860300ee38ca034c0051716000c6fa800f1b52233c0a081af0a262e1c0138a3d1a6e0384413871b1b762eac6e8814905be0ecc0238f0905ce03ec01040279716000c6fa800f1b52233c0a081af1ba23c240028513170e28744bb85850e3624144758dbb0f4e209c01380050a262e1c004402796fe347c082803b0d062d4c408803302920b7c1d9804700460184003802108b2009c1548063800a2e2c4bb8a1d0a262e1c199845909da1b0c1b9803316ae1614476871b01b612bc45a83a30eda1cdc4dd814d155a29cc43684a480c336a44678dbb0f4e2e2c0018df51a3e20440a4860300ab012c7194051970e0022007cb8b000a144c5c389770eb201845c580db00a200142168b570eb212bc2898b87066628744bb8441147a00245bf803b09021a0c5a9863b031a176c42d85a30d261c842ae85f30f6609b415285cd00b20054057829108fa04a44b68a6d050e158400780550981018600480db17162dfc24086830c76216c2d18721074501460028513170e00cc5c7402181923cf47be8967014e00841e5404b858a01ea020c4f504b500462928011025500ce199880a804f00540e64021971e2e2c00280030042233c6dd8005000e009c0028033006a38ca019c0051d7a144c5c38007001200ca013c0271da63b440048084804f293c4a7861d00960104719402180ce013c0138b871da200ac2898aef118e0adc75e8577014a218c58f83a70756008410082070b32166c46a82c105a605dc4b284e314a60ea4157816a804f0184027806700a238cc5c5861d163e2d5c506802700c61b6c238847303f9018e36d83330f460eec09481fc804f2e2c510800512ee036c01480030a6e38246dd8df51a3e00044088ed310c6009c75e865314f22d4c2578631123a018c39d82bd1a6d01860048b7e80a3010c36d811b0b4a0fdc1dd8524809f013c02082c500f5013e4678b8b000637d47198051009e024a028cb8f1b762e2c00280031bea2e1c0158aef118e024c2bb886f0f4e035c048884b055e027405e817702d5013e12d80091a3d012e5c580031bea00841028093162a1e9a020c02b0db601a201ac1a7054d00ce5c580031bea347c12d809280131b6c006400780be034c0568ebc800b001419980090db6001a006c333000f0cf400340058012029401880331716000c29b8df51c1206cc6dd832b0866036c00480811c66107c17c8b87170a0294006875916ae2d4c61a8005171e28347848b890aee0b9c7be8aef0b1a3e3c78d8f3d059221cc41d85ab1a6e071422385470096024c2e3824b082a032440f896700b2029c2ee83cb0116205a019cb8b0006002436d85371bea38240d98dbb065610cc0408e33083e0be45c38b85014a00343ac8b5716a600145c78a0d1e122e242bb82e71efa2bbc7688f1b1e7a026c1c68967014e0f2c40b80d30126151c69b8823056200fc27785ab00e604340888699018500c636d8b0d059e02d2006c005171e00345c580031d7a039c7198df51b52233c0a082e71efa036c2c68f8f1e7a28347848033000a2e3c5c58a0d1712002401a8b87014a15dc27780910562036c36d80bd086211c42d2819b122e1e4c1f982a50d3201fc20080310f8e044c08880950b7d00ce69b8107104e013c20f8093013100360048005171e00d45c582b1170e2bbc06d8a0d0aee2e2445a8041054a00cc0d5800d1a6e290430082b910e612e420a879d08be1d8c39b820901d213c43d8400d800a2e2c0018a0d17123c240738e331bea36a4467814105ce041c413804f083e024c006404180121b6c2d280910c6d00d65c2806f02f1003600486db05623df478d8f3d0496032404884ef0862259c00a80a7050e245c3c983cb00fe00c4067400580121b6c23280050ae60b441dd80ea800b002436d800508ca15cc16883bb03ad00165c5857301de002423282d1077601045c38aef0db6036c24b838107620b340288b890612251c01a84fb00c2023c5c580030ae60c24077846505a20ec45c480db092e00d427d8f7d0012001436d80691c6637d469b844702820eec02082cd0a8e))) (q (q (ReplayFast.packedGroup 5 0x3cf400c861b12ee2884006842b01da3c24014884500be03343978f7d12ce002436d8ed1001e218c00e80a6801b005c5c58005003225dc00a80070252245c510803f09de036c2ce8357001a2e2c0018553011a00e2006c0290ba61b6c5c580150252245c0028a39050e0fcc007800d0d32112c5c7805913a5007658f8067079500660038b8b00062e2401b8553011a10ac5e3859d0071005e5c580030112001419f8333066e0ce45c3821d171210ac03a40139716000c0448683000a049401b8013067e0ccc1d78b86802700640728017002a00440038ebd00263c2402f8b8b0006049401b8089010e0ac421384e51b52007423286db01d500764228020803300fc15881a5018202fc2d2802d0029005e5c58003002600140038125006e25dc01f82b109de0adc00c824312ba15542a281c313be14a42bb82fd09aa09a432d80d51329004e5c58003010e007c00e8007007e0ac4215815f01620cdc1774011802238cc0098b8b000637d4013801700222e140028b8b141a2e2427a8a21170e045c000833f0252005448b802e804f2dfc690806d0125008e1408b7e802f2e2c0018df5002634dc0088e330a8e024a008c01700862e240084017802e001452b8000802f012c5c3401380262e2c062869102f1004e0098023002d004613c8010804700140bc8034802f008c01d802300262e2c00182b1007e005c0138b8b004613bc5c288730026001406d89771442177c0208759006611942ba832d00d6017429d8a1701e22bda020c005171625dc0138a210bbe04a400a8023170a36a40208465017901061be804e802f2e2400b842b018e040c34c807480772e1c0044033970a1d645c5800516ae25dc51085df04fe180443980db171e2bbc06c802f118e08ec3c7809f05f62ac44ec88b30d46257c30f87830ef61e32017c4ef08ba0f3405181ef00f214b421240278046004c0138b871a4238cc5c580031bea010404940279a4238cc5c580031bea009c5c584ef000a28f438d819d00660674277802e80672e3c07a88c70a0e182426a81f303de07d434c85a500f2014c2968250804f096c0494025971202341d880328047004c0118b871a3e2e2c0018df5008638cc01380928047041468f8005171628f400088c71712141c01188030056012a011cb8b000637d4719809304b602e41068a8b076e2e642d2401380262e1c01180bf1a3e2e2c00181431bea009c0494013800a00ec5c580031bea024c01280131716000c6fa80050076024c0228013000a2e2c0018df50076024c51e8aef118e141c0238d21086a037406f80e3017e03042d28b8b0006001c277859d052602a400a80b0808f) (ReplayFast.packedGroup 4 0x24002800d000228345c4400d800e3af40088b8b000637d46dd832b0012209c0d38e33083e135c015861d1e7a3b4c43181ed001a0f2c0558066801b00240158b8b000600440038ebd1da6218c30e8df51b76002c1958d1f04b6209c37981a71c66028420f84d703da004c0d181ab1e7a0f0c053854f08b20e12004c563004a00240068873001e1b6c3ac8065077600f2004c00908ca0054199850309a10056048801509de0244004846509a606ac1f5401581a210c2007c009001a00145c580fb170e03d42008a81067e0aa40074009971e003400a88730eb217d452b80051716036c0048b8706ca03d4300853105562bbc463809f009a10f43be8a07073628340c485c2802b295c7198b8b000637d46dd832b0866107c00b8a0d1e1100360068a571c6500365c58003002a0244006854917123c246fa8dbb0656209c20f801708ca02f200bc0071b52004475e805f0112109c27282e70041005600a800d1716000c00385491e12004475e8df51b760cac413841f00be109c27280051712186c02b8f3d038e019c1e583cf002e029c2a78459128d005e23280bb017900565c580030c6200346fa8dbb0046194a009c219012d00366dd8b8b000637d41958827083e004c0068009170d003600b8b8b00060ac40038ebd084e1394008800501b6)) (q (ReplayFast.packedGroup 2 0x458686db0b4a0b3c052801a8013000c27a8b86800f28345c44003801e00345c580031bea36ec00580071d7a0cac00488270de600ac199861d0022001479e801309ca28345c48f090c36021402f80cd1da6218c58f806707960f3c02480a68027015420f400f801a002401583330a550036004802b01f6) (ReplayFast.packedGroup 1 0x5c88001141a2e22000c005170e0214000800317050016000871b1705000e05280308003001400180070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8040400000000000040000000000000040008000480200000a4200080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8040400000000000040000000000000040008000480200000a4200080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8040400000000000040000000000000040008000480200000a4200080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 45, 50, 53, 55, 77, 87, 90, 107, 122, 182, 234, 242, 251] 0x8040400000000000040000000000000040008000480200000a4200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
